"""Screen accepted opening piece sacrifices in a PGN of strong players."""
import argparse
from collections import Counter
import json
import re
from pathlib import Path

import chess
import chess.engine

from material import balance, mine, observed_games, swing


def played_gain(choice, setter, target, game):
    board = choice.copy()
    ledger = []
    for token in game['played_line'].split():
        san = re.sub(r'^\d+\.+', '', token)
        if san:
            board.push_san(san)
            if not any(board.legal_moves):
                break
            ledger.append(balance(board, setter))
    for depth in (3, 5, 7):
        if len(ledger) > depth + 1 and max(ledger[:depth]) < target <= min(ledger[depth:depth+2]):
            return dict(depth=depth, ledger=ledger)
    return None


def screen(path, games, engine, counts):
    for name, before, prefix, offer, bait, game in observed_games(path, games, 9):
        counts['capture decisions'] += 1
        setter = before.turn
        move = before.parse_san(offer)
        spent = swing(before, move)
        choice = before.copy()
        choice.push(move)
        take = choice.parse_san(bait)
        piece = choice.piece_type_at(take.to_square)
        if piece not in (chess.KNIGHT, chess.BISHOP, chess.ROOK, chess.QUEEN):
            continue
        cost = swing(choice, take) - spent
        after = choice.copy()
        after.push(take)
        if cost < 2 or balance(after, setter) >= 0:
            continue
        counts[chess.piece_name(piece)] += 1
        if engine:
            hit = mine(engine, name, before.copy(), prefix, offer, 2, bait)
        else:
            baseline = balance(before, setter)
            target = max(1, baseline + 2)
            line = played_gain(choice, setter, target, game)
            hit = dict(opening=name, prefix=prefix, offer=offer, bait=bait, baseline=baseline,
                       threshold=target, **line) if line else None
        if hit:
            yield dict(**hit, **game, piece=chess.piece_name(piece), square=chess.square_name(take.to_square),
                       net_cost=cost, offer_capture_value=spent, moved_piece_taken=move.to_square==take.to_square)



def recheck(data, engine):
    """Recheck the accepted capture, even if the game converted it more slowly."""
    if data.get('mode') != 'played':
        raise ValueError('expected output from --played')
    for t in data['hits']:
        board = chess.Board()
        for san in t['prefix'].split():
            board.push_san(san)
        hit = mine(engine, t['opening'], board, t['prefix'], t['offer'], 2, t['bait'])
        if hit:
            yield {**t, **hit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='PGN or --played JSON when rechecking')
    parser.add_argument('output', type=Path)
    parser.add_argument('--games', type=int, default=1000)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--recheck-played', action='store_true', help='verify the nominations in a played-line JSON file')
    modes.add_argument('--played', action='store_true', help='screen actual 3/5/7-ply returns without proving a force')
    parser.add_argument('--engine', default='stockfish')
    args = parser.parse_args()
    if args.games < 1:
        parser.error('games must be positive')
    counts = Counter()
    source = args.source.name
    game_limit = args.games
    if args.played:
        mode = 'played'
        hits = list(screen(args.source, args.games, None, counts))
    else:
        with chess.engine.SimpleEngine.popen_uci(args.engine) as engine:
            engine.configure({'Threads': 1, 'Hash': 16})
            if args.recheck_played:
                mode = 'verified from played candidates'
                data = json.loads(args.source.read_text())
                hits = list(recheck(data, engine))
                counts['played candidates'] = len(data['hits'])
                source, game_limit = data['source'], data['game_limit']
            else:
                mode = 'verified'
                hits = list(screen(args.source, args.games, engine, counts))
    args.output.write_text(json.dumps(dict(source=source, game_limit=game_limit, mode=mode,
                                           counts=counts, hits=hits), indent=2) + '\n')


if __name__ == '__main__':
    main()
