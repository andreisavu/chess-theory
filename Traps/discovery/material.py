"""Mine observed opening offers for delayed, consolidated material traps."""
import argparse
import json
import subprocess
from itertools import islice
from pathlib import Path

import chess
import chess.engine
import chess.pgn

from find import HERE, ROOT, VALUE, mate_one, strategy


def balance(board, side):
    return sum(VALUE[k] * (len(board.pieces(k, side)) - len(board.pieces(k, not side)))
               for k in chess.PIECE_TYPES if VALUE[k])


def swing(board, move):
    captured = board.piece_type_at(move.to_square)
    gain = 1 if board.is_en_passant(move) else VALUE[captured or 0]
    return gain + (VALUE[move.promotion] - 1 if move.promotion else 0)


def finish(board, score, target):
    for move in board.legal_moves:
        total = score + swing(board, move)
        if total < target:
            continue
        board.push(move)
        safe = any(board.legal_moves) and all(total - swing(board, r) >= target
                                              for r in board.legal_moves)
        if safe:
            for reply in list(board.legal_moves):
                board.push(reply)
                live = any(board.legal_moves)
                board.pop()
                if not live:
                    safe = False
                    break
        board.pop()
        if safe:
            return move
    return None


def punishment(board, target):
    side = board.turn
    initial = balance(board, side)
    if finish(board, initial, target):
        return None
    # Nominate captures and checks. The independent verifier admits quiet moves.
    for move in list(board.legal_moves):
        if not (board.is_capture(move) or board.gives_check(move)):
            continue
        score = initial + swing(board, move)
        first = board.san(move)
        board.push(move)
        answers = sorted(board.legal_moves, key=lambda r: -swing(board, r))
        branches = []
        for reply in answers:
            available = score - swing(board, reply)
            san = board.san(reply)
            board.push(reply)
            last = finish(board, available, target)
            if last:
                branches.append([san, board.san(last)])
            board.pop()
            if not last:
                break
        board.pop()
        if answers and len(branches) == len(answers):
            return first, branches
    return None


def analysis(engine, board, nodes, **options):
    return engine.analyse(board, chess.engine.Limit(nodes=nodes), game=object(), **options)


def corpus(engine):
    seen = set()
    ranked = set()
    for line in (HERE / 'positions.tsv').read_text().splitlines():
        name, moves = line.split('\t')
        board = chess.Board()
        prefix = []
        for san in moves.split():
            offers = [san]
            fen = board.fen()
            if fen not in ranked:
                ranked.add(fen)
                top = analysis(engine, board, 1000, multipv=3)
                offers.extend(board.san(info['pv'][0]) for info in top)
            for offer in offers:
                key = fen, offer
                if key not in seen:
                    seen.add(key)
                    yield name, board.copy(), ' '.join(prefix), offer, None, {}
            prefix.append(san)
            board.push_san(san)


def observed_games(path, limit, continuation_plies=5):
    """Emit only captures actually played on moves 1–15 in standard-start games."""
    seen = set()
    with path.open() as stream:
        for game in islice(iter(lambda: chess.pgn.read_game(stream), None), limit):
            if game.errors:
                raise ValueError(game.errors)
            board = game.board()
            if board.fen() != chess.STARTING_FEN or board.chess960 or type(board) is not chess.Board:
                continue
            ratings = [game.headers.get(k, '') for k in ('WhiteElo', 'BlackElo')]
            if not all(r.isdecimal() and int(r) >= 2500 for r in ratings):
                continue
            history = []
            opening = list(islice(game.mainline_moves(), 29 + continuation_plies))
            for ply, move in enumerate(opening[:30]):
                san = board.san(move)
                if history and board.is_capture(move):
                    before = board.copy()
                    before.pop()
                    key = before.fen(), history[-1], san
                    if key not in seen:
                        seen.add(key)
                        witness = dict(game=game.headers.get('Site'), ratings=ratings,
                                       time_control=game.headers.get('TimeControl'),
                                       played_line=board.variation_san(opening[ply:ply+continuation_plies]))
                        yield (game.headers.get('Opening', 'Game'), before, ' '.join(history[:-1]),
                               history[-1], san, witness)
                history.append(san)
                board.push(move)


def observer(engine, choice, bait, escape):
    readings = []
    for nodes in (100, 1000, 10000):
        best = analysis(engine, choice, nodes)
        scores = {}
        for label, move in [('bait', bait), ('escape', escape)]:
            info = analysis(engine, choice, nodes, root_moves=[move])
            scores[label] = str(info['score'].pov(choice.turn))
        readings.append(dict(nodes=nodes, best=choice.san(best['pv'][0]), **scores))
    return readings


def mine(engine, name, board, prefix, offer, gain, played=None):
    setter = board.turn
    baseline = balance(board, setter)
    target = max(1, baseline + gain)
    board.push_san(offer)
    replies = list(board.legal_moves)
    for bait in ([board.parse_san(played)] if played else replies):
        if not board.is_capture(bait):
            continue
        bait_san = board.san(bait)
        board.push(bait)
        hook = balance(board, setter)
        tree = punishment(board, target)
        if tree and (mate_one(board) or strategy(board, checks_only=False)):
            tree = None
        board.pop()
        if not tree:
            continue
        alternatives = [m for m in replies if swing(board, m) < swing(board, bait)]
        if not alternatives:
            continue
        preferred = analysis(engine, board, 10000, root_moves=alternatives)['pv'][0]
        for escape in [preferred, *(m for m in alternatives if m != preferred)]:
            escape_san = board.san(escape)
            board.push(escape)
            immediate = (finish(board, balance(board, setter), target) or mate_one(board) or
                         strategy(board, checks_only=False))
            board.pop()
            if immediate:
                continue
            command = [ROOT / '.lake/build/bin/checkTrapFork', 'start', prefix, offer,
                       bait_san, escape_san, '3', str(gain)]
            checked = subprocess.run(command, capture_output=True, text=True)
            if checked.returncode == 1:
                continue
            checked.check_returncode()
            return dict(opening=name, prefix=prefix, offer=offer, bait=bait_san,
                        escape=escape_san, baseline=baseline, after_bait=hook,
                        after_escape=balance(board, setter)-swing(board, escape),
                        threshold=target, gain=gain, observer=observer(engine, board, bait, escape),
                        first=tree[0], replies=tree[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gain', type=int, default=2)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--pgn', type=Path, help='mine captures actually played by 2500+ opponents')
    parser.add_argument('--games', type=int, default=1000, help='maximum PGN records to read')
    parser.add_argument('--engine', default='stockfish')
    args = parser.parse_args()
    if args.gain < 1:
        parser.error('gain must be positive')
    if args.games < 1:
        parser.error('games must be positive')
    hits = []
    count = 0
    with chess.engine.SimpleEngine.popen_uci(args.engine) as engine:
        engine.configure({'Threads': 1, 'Hash': 16})
        version = engine.id['name']
        samples = observed_games(args.pgn, args.games) if args.pgn else corpus(engine)
        for count, (name, board, prefix, offer, played, witness) in enumerate(samples, 1):
            hit = mine(engine, name, board, prefix, offer, args.gain, played)
            if hit:
                print(name, offer, hit['bait'], hit['escape'], flush=True)
                hits.append({**hit, **witness})
    args.output.write_text(json.dumps(dict(engine=version, samples=count, traps=hits), indent=2) + '\n')


if __name__ == '__main__':
    main()
