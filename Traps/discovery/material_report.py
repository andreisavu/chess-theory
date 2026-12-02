"""Render observed material traps and their engine recognition profiles as Markdown."""
import argparse
import json
from pathlib import Path

import chess
import chess.engine


def score(text):
    if text.startswith('#'):
        return chess.engine.MateGiven if text == '#+0' else chess.engine.Mate(int(text[1:]))
    return chess.engine.Cp(int(text))


def practical(trap):
    """Screen for an approximately playable escape and a substantial evaluation loss."""
    r = trap['observer'][-1]
    escape = score(r['escape']).score(mate_score=100000)
    bait = score(r['bait']).score(mate_score=100000)
    return escape >= -100 and escape - bait >= 100


def line(board, tokens):
    replay = board.copy()
    return board.variation_san([replay.push_san(san) for san in tokens])


def report(data, profiles):
    rows = data['traps']
    all_scores = [t['scores'] for t in profiles['records']]
    counts = [sum(p['free_choice'][d]['avoids'] is True for p in all_scores) for d in range(4)]
    out = ['# Opening captures with a forced material cost', '',
           f"{len(rows)} of {data['samples']:,} distinct sampled decisions passed the material "
           'checker. Every capture in this report was played in the cited game.', '',
           f"Given the decision board alone, native Sunfish selected a verified defense in "
           f"{', '.join(map(str, counts))} of {len(rows)} cases at nominal depths 1, 2, 3 and 4, "
           'respectively. A defense can be any legal move that avoids both bounded punishments.', '',
           f"{data['engine']} scores are from the defender’s perspective in centipawns or mate "
           'distance. They screen for compensation. The depth experiment below uses Sunfish.', '']
    shortlist = [t for t in rows if practical(t)]
    out.extend(['## Practical shortlist', '',
                'At 10,000 Stockfish nodes, require the recorded escape to score at least '
                '−100 cp for the defender and improve on the capture by at least 100 cp. '
                'These cutoffs prioritize roughly playable alternatives and filter materially '
                'losing captures with positional compensation.', ''])
    out.extend([f"- {t['opening']} · {t['offer']} / {t['bait']} (escape {t['escape']})"
                for t in shortlist] or ['No capture met both thresholds.'])
    out.append('')
    key = lambda t: tuple(t[k] for k in ('prefix', 'offer', 'bait', 'escape'))
    profiles = {key(t): t['scores'] for t in profiles['records']}
    out.extend(['## Calculation horizon', '',
                'Each cell is the strict Sunfish score for the escape minus the score for '
                'the bait, from the defender’s perspective. Positive values favor the escape. '
                'Plies are counted after the defender’s candidate move.', '',
                '| Offer / capture | Static | 1 ply | 2 plies | 3 plies | 4 plies |',
                '|---|---:|---:|---:|---:|---:|'])
    for t in rows:
        s = profiles[key(t)]
        gaps = [a-b for a,b in zip(s['escape']['fixed'], s['bait']['fixed'])]
        out.append('| ' + t['offer'] + ' / ' + t['bait'] + ' | ' +
                   ' | '.join(f'{gap:+d}' for gap in gaps) + ' |')
    out.append('')
    for t in rows:
        board = chess.Board()
        for san in t['prefix'].split():
            board.push_san(san)
        side = chess.COLOR_NAMES[board.turn].capitalize()
        out.extend([f"## {t['opening']}", '',
                    f"**{line(board, [t['offer'], t['bait']])}** allows {side} to force a live "
                    f"material balance of at least **+{t['threshold']}**. "
                    f"Before the offer {side} stood at {t['baseline']:+d}, and immediately "
                    f"after the capture at {t['after_bait']:+d}. "
                    f"The escape is **{line(board, [t['offer'], t['escape']])}**.", '',
                    f"Opening prefix: `{t['prefix']}`.", '',
                    f"Played continuation: `{t['played_line']}`. "
                    f"Ratings (White / Black): {' / '.join(t['ratings'])}. "
                    f"[Game]({t['game']})", '',
                    f"One forcing continuation is "
                    f"`{line(board, [t['offer'], t['bait'], t['first'], *t['replies'][0]])}`. "
                    f"The witness covers {len(t['replies'])} legal replies to {t['first']}.", '',
                    '| Nodes | Bait | Escape | Unrestricted best |',
                    '|---:|---:|---:|---|'])
        for r in t['observer']:
            out.append(f"| {r['nodes']:,} | {r['bait']} | {r['escape']} | {r['best']} |")
        free = profiles[key(t)]['free_choice']
        choices = [f"{c['move']} ({'escapes' if c['avoids'] else 'allows gain or mate'})"
                   if c['move'] else 'unresolved' for c in free]
        out.extend(['', 'Given the board alone, Sunfish chose ' + ', '.join(choices) +
                    ' at nominal depths 1–4 from the decision.', ''])
        out.extend(['Native Sunfish preference at nominal depths 1–4: ' +
                    ', '.join('escape' if a[0] > b[1] else 'bait' if b[0] > a[1] else 'overlap'
                              for a,b in zip(profiles[key(t)]['escape']['native'],
                                             profiles[key(t)]['bait']['native'])) + '.', ''])
    return '\n'.join(out).rstrip() + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('sunfish', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.write_text(report(json.loads(args.input.read_text()), json.loads(args.sunfish.read_text())))
