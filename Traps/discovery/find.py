"""Discover bounded mate forks and verify selected forks with the Lean executable."""
import argparse
import json
from pathlib import Path
import subprocess

import chess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VALUE = (0, 1, 3, 3, 5, 9, 0)


def mate_one(board):
    for move in board.legal_moves:
        if board.gives_check(move):
            board.push(move)
            mate = board.is_checkmate()
            board.pop()
            if mate:
                return move
    return None


def strategy(board, checks_only):
    """One attacking move, every legal answer, one mating move per answer."""
    for move in board.legal_moves:
        if checks_only and not board.gives_check(move):
            continue
        first = board.san(move)
        board.push(move)
        replies = list(board.legal_moves)
        lines = []
        for reply in replies:
            san = board.san(reply)
            board.push(reply)
            mate = mate_one(board)
            if mate:
                lines.append([san, board.san(mate)])
            board.pop()
            if not mate:
                break
        board.pop()
        if replies and len(lines) == len(replies):
            return first, lines
    return None


def discover(board):
    found = []
    for offer in list(board.legal_moves):
        offer_san = board.san(offer)
        board.push(offer)
        siblings = list(board.legal_moves)
        captures = [m for m in siblings if board.is_capture(m)]
        escapes = {}
        for bait in captures:
            piece = board.piece_type_at(bait.to_square) or chess.PAWN
            bait_san = board.san(bait)
            board.push(bait)
            quick = mate_one(board)
            tree = (board.san(quick), []) if quick else strategy(board, checks_only=True)
            depth = 1 if quick else 3
            board.pop()
            if not tree:
                continue
            if depth not in escapes:
                escapes[depth] = None
                for alternative in sorted(siblings, key=board.is_capture, reverse=True):
                    board.push(alternative)
                    avoids = not mate_one(board) and (depth == 1 or not strategy(board, checks_only=False))
                    board.pop()
                    if avoids:
                        escapes[depth] = board.san(alternative)
                        break
            escape = escapes[depth]
            if escape:
                found.append(dict(offer=offer_san, bait=bait_san, escape=escape,
                                  depth=depth, value=VALUE[piece], takes_offer=bait.to_square == offer.to_square,
                                  attack=tree[0], replies=tree[1]))
        board.pop()
    return sorted(found, key=lambda f: (-f['depth'], -f['takes_offer'], -f['value'], f['offer'], f['bait']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fen', default='start', help='origin for a single fragment')
    parser.add_argument('--prefix', help='space-separated SAN from origin (empty is legal)')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    seeds = [('Fragment', args.prefix or '')] if args.prefix is not None or args.fen != 'start' else [
        line.split('\t') for line in (HERE / 'positions.tsv').read_text().splitlines()]
    # Index concrete replay histories by full FEN. Keeping the clocks in the key
    # lets a fragment be replayed with its original move numbers.
    positions = {}
    for name, prefix in seeds:
        board = chess.Board() if args.fen == 'start' else chess.Board(args.fen)
        if not board.is_valid():
            raise ValueError('Invalid fragment origin')
        history = []
        def record():
            entry = positions.setdefault(board.fen(), [])
            witness = (name, ' '.join(history))
            if witness not in entry:
                entry.append(witness)
        for san in prefix.split():
            if args.fen == 'start' and args.prefix is None:
                record()
            board.push_san(san)
            history.append(san)
        record()
    rows = []
    for fen, histories in positions.items():
        name, prefix = histories[0]
        forks = discover(chess.Board(fen))
        if forks:
            f = forks[0]
            subprocess.run([ROOT / '.lake/build/bin/checkTrapFork', args.fen, prefix,
                            f['offer'], f['bait'], f['escape'], str(f['depth'])], check=True)
            rows.append(dict(name=name, origin=args.fen, prefix=prefix, fen=fen,
                             histories=histories, candidates=len(forks), **f))
    print(f'{len(positions)} positions, {len(rows)} with a verified fork', flush=True)
    args.output.write_text(json.dumps(rows, indent=2, ensure_ascii=False) + '\n')


if __name__ == '__main__':
    main()
