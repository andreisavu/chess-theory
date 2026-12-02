"""Measure recognition of a verified fork with native and strict-ply Sunfish observers."""
import argparse
import hashlib
import importlib.util
import json
import subprocess
from pathlib import Path

import chess

from find import ROOT

INF = 1_000_000


def engine_move(engine, board, move):
    source, dest = (engine.parse(chess.square_name(s)) for s in (move.from_square, move.to_square))
    if not board.turn:
        source, dest = 119 - source, 119 - dest
    promo = chess.piece_symbol(move.promotion).upper() if move.promotion else ''
    return engine.Move(source, dest, promo)


def fixed(engine, board, position, depth, alpha, beta):
    """Full legal minimax with the opening piece-square evaluator and a hard ply cutoff."""
    if depth == 0 and any(board.legal_moves):
        return position.score
    moves = list(board.legal_moves)
    if not moves:
        return -INF + 100 if board.is_check() else 0
    ranked = [(position.value(sm), m, sm) for m in moves
              for sm in [engine_move(engine, board, m)]]
    best = -INF
    for _, move, sm in sorted(ranked, key=lambda x: -x[0]):
        board.push(move)
        value = -fixed(engine, board, position.move(sm), depth - 1, -beta, -alpha)
        board.pop()
        best = max(best, value)
        alpha = max(alpha, best)
        if alpha >= beta:
            break
    return best


def native(engine, history, maximum):
    """Collect completed MTD score brackets, expressed from the defender's perspective."""
    scores = []
    lo, hi = 1 - engine.MATE_UPPER, engine.MATE_UPPER
    candidate = None
    for depth, gamma, score, move in engine.Searcher().search(history):
        if score >= gamma:
            lo = max(lo, score)
            if move is not None:
                candidate = move
        else:
            hi = min(hi, score)
        if hi - lo <= engine.EVAL_ROUGHNESS:
            scores.append(([-hi, -lo], candidate))
            candidate = None
            if depth == maximum:
                return scores
            lo, hi = 1 - engine.MATE_UPPER, engine.MATE_UPPER
    raise RuntimeError('Incomplete Sunfish search')


def profile(engine, trap, maximum):
    branches = {}
    for label in ('bait', 'escape'):
        engine.pst['K'] = engine.K_MID
        board = chess.Board()
        history = [engine.hist[0]]
        for san in [*trap['prefix'].split(), trap['offer'], trap[label]]:
            move = board.parse_san(san)
            history.append(history[-1].move(engine_move(engine, board, move)))
            board.push(move)
        strict = [-fixed(engine, board, history[-1], d, -INF, INF) for d in range(maximum + 1)]
        branches[label] = dict(fixed=strict, native=[v for v, _ in native(engine, history, maximum)])
    board.pop()
    legal = {engine_move(engine, board, m): board.san(m) for m in board.legal_moves}
    avoided = {trap['bait']: False, trap['escape']: True}
    choices = []
    for _, selected in native(engine, history[:-1], maximum):
        san = legal.get(selected)
        if san is not None and san not in avoided:
            run = subprocess.run([ROOT / '.lake/build/bin/checkTrapFork', 'start', trap['prefix'],
                                  trap['offer'], trap['bait'], san, '3', str(trap['gain'])],
                                 capture_output=True, text=True)
            if run.returncode not in (0, 1):
                raise RuntimeError(run.stderr)
            avoided[san] = run.returncode == 0
        choices.append(dict(move=san, avoids=avoided.get(san)))
    branches['free_choice'] = choices
    return branches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('engine', type=Path, help='sunfish.py from the documented upstream revision')
    parser.add_argument('findings', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--plies', type=int, default=4)
    args = parser.parse_args()
    if args.plies < 1:
        parser.error('plies must be positive')
    spec = importlib.util.spec_from_file_location('trap_sunfish', args.engine)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    records = []
    for t in json.loads(args.findings.read_text())['traps']:
        records.append({k: t[k] for k in ('prefix', 'offer', 'bait', 'escape')})
        records[-1]['scores'] = profile(engine, t, args.plies)
    result = dict(engine=engine.version, sha256=hashlib.sha256(args.engine.read_bytes()).hexdigest(),
                  plies_after_reply=args.plies, records=records)
    args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
