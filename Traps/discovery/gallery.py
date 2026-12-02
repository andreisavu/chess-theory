"""Compile verified JSON into browser-readable replay frames for the offline gallery."""
import argparse
import json
from pathlib import Path

import chess


def frame(board, san, move=None):
    return dict(board=board.board_fen(), label=san,
                squares=[] if move is None else [move.from_square, move.to_square])


def advance(board, san):
    move = board.parse_san(san)
    label = f"{board.fullmove_number}{'.' if board.turn else '…'}{san}"
    board.push(move)
    return frame(board, label, move)


def replay(row):
    board = chess.Board() if row['origin'] == 'start' else chess.Board(row['origin'])
    history = [frame(board, 'Start')]
    history += [advance(board, san) for san in row['prefix'].split()]
    if board.fen() != row['fen']:
        raise ValueError('Replay diverged from the discovered position')
    offer = advance(board, row['offer'])
    escape = advance(board.copy(), row['escape'])
    bait = advance(board, row['bait'])
    attack = advance(board, row['attack'])
    defenses = []
    if row['depth'] == 3:
        if set(reply for reply, _ in row['replies']) != {board.san(m) for m in board.legal_moves}:
            raise ValueError('Incomplete strategy')
        for reply, mate in row['replies']:
            branch = board.copy()
            defenses.append([advance(branch, reply), advance(branch, mate)])
            if not branch.is_checkmate():
                raise ValueError('Invalid mating finish')
    elif not board.is_checkmate():
        raise ValueError('Invalid immediate finish')
    return dict(name=row['name'], depth=row['depth'], history=history, offer=offer,
                escape=escape, bait=bait, attack=attack, defenses=defenses)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('findings', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    data = [replay(row) for row in json.loads(args.findings.read_text())]
    data.sort(key=lambda row: -row['depth'])
    args.output.write_text('const traps = ' + json.dumps(data, ensure_ascii=False) + ';\n')
