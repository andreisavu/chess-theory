"""Look up a mating outcome and recover its checked forks and recorded histories."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

import chess


def index_finishes(rows):
    by_position = defaultdict(list)
    by_move = defaultdict(list)
    for row in rows:
        source = chess.Board(row['fen'])
        lines = row['replies'] or [[]]
        for continuation in lines:
            suffix = [row['offer'], row['bait'], row['attack'], *continuation]
            board = source.copy()
            for san in suffix:
                board.push_san(san)
            if not board.is_checkmate():
                raise ValueError('Unfinished strategy line')
            entry = row, suffix
            by_position[board.fen()].append(entry)
            by_move[suffix[-1]].append(entry)
    return by_position, by_move


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--findings', type=Path, default=Path(__file__).with_name('findings.json'))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--mate', help='final move in SAN, such as Qe6#')
    group.add_argument('--fen', help='exact terminal FEN, including move counters')
    args = parser.parse_args()
    positions, moves = index_finishes(json.loads(args.findings.read_text()))
    matches = moves.get(args.mate, []) if args.mate else positions.get(chess.Board(args.fen).fen(), [])
    for row, suffix in matches:
        for prefix in dict.fromkeys(p for _, p in row['histories']):
            board = chess.Board() if row['origin'] == 'start' else chess.Board(row['origin'])
            path = board.variation_san([*parse_line(board, prefix.split() + suffix)])
            print(f"{row['name']} | {path} | escape {row['escape']}")
    if not matches:
        print('No matching finish in these findings.')


def parse_line(board, tokens):
    replay = board.copy()
    for san in tokens:
        yield replay.push_san(san)


if __name__ == '__main__':
    main()
