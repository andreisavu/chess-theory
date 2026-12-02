"""Blind opening decisions with a declared calculation horizon and a Lean-scored defense."""
import argparse
import json
import random
import subprocess
from pathlib import Path
from time import monotonic

import chess

from find import HERE, ROOT
from material_report import practical


def choose(board, prompt):
    while True:
        try:
            return board.san(board.parse_san(input(prompt).strip()))
        except ValueError:
            print('Enter a legal move in SAN.')


def trial(t, moves):
    board = chess.Board()
    for san in [*t['prefix'].split(), t['offer']]:
        board.push_san(san)
    print(board.unicode(borders=True))
    print(f"{chess.COLOR_NAMES[board.turn].capitalize()} to move. "
          f"Try calculating {moves} full moves ({2*moves} plies) beyond each candidate reply.")
    start = monotonic()
    selected = choose(board, 'Your move: ')
    elapsed = round(monotonic() - start, 2)
    # Commit the free choice before displaying the candidate capture.
    board.push_san(t['bait'])
    print(f"If the defender plays {t['bait']}, what continuation did you anticipate?")
    text = input('Enter a SAN line, or leave empty: ').strip()
    forecast = []
    for token in text.split():
        try:
            san = board.san(board.parse_san(token))
        except ValueError:
            break
        board.push_san(san)
        forecast.append(san)
    run = subprocess.run([ROOT / '.lake/build/bin/checkTrapFork', 'start', t['prefix'],
                          t['offer'], t['bait'], selected, '3', str(t['gain'])],
                         capture_output=True, text=True)
    if run.returncode not in (0, 1):
        raise RuntimeError(run.stderr)
    print('Avoids the bounded material loss and mate horizon.' if run.returncode == 0 else
          'Allows the bounded material loss or a forced mate within the horizon.')
    print(f"Verified escape {t['escape']}; one punishment starts {t['first']}.")
    return dict(prefix=t['prefix'], offer=t['offer'], attempted_full_moves=moves,
                chosen=selected, avoids=run.returncode == 0, seconds_to_choice=elapsed,
                forecast=text, legal_forecast_plies=len(forecast))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=HERE / 'rapid-material.json')
    parser.add_argument('--practical', action='store_true', help='require a playable escape and a 100 cp improvement')
    parser.add_argument('--moves', type=int, required=True)
    parser.add_argument('--count', type=int, default=1)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--log', type=Path, required=True)
    args = parser.parse_args()
    records = json.loads(args.input.read_text())['traps']
    if args.practical:
        records = [t for t in records if practical(t)]
    if args.moves < 1 or not 1 <= args.count <= len(records):
        parser.error('choose a positive horizon and an available number of trials')
    for item in random.Random(args.seed).sample(records, args.count):
        answer = trial(item, args.moves)
        with args.log.open('a') as stream:
            stream.write(json.dumps(answer) + '\n')
