'use strict';
const el = id => document.getElementById(id);
const glyphs = {k:'♚', q:'♛', r:'♜', b:'♝', n:'♞', p:'♟'};
const notes = {
  'Nxe5 Bxd1': 'The knight steps out of the pin and leaves the queen hanging. Once the bishop takes it, White checks on f7 and the other knight closes the net on d5.',
  'Nxe4 Bxd8': 'The bishop can take Black’s queen on d8. Black uses the tempo to pull the white king onto e2, where the second bishop delivers mate.',
  'Qb3 Nxe4': 'Black picks up the e-pawn. The bishop check on f7 drives the king to e7 or d7. The queen reaches e6 against either defense.',
  'O-O-O Nxe4': 'Castling puts a rook on the open d-file. If the knight takes e4, a bishop check deflects the black queen from its guard of d8 and the rook enters on d8.',
  'Bxh2 Nxh2': 'Both the knight and the rook can recapture on h2. Moving the knight gives the black queen a check on h4. The pawn block on g3 lasts one move.',
  'Qf3 Qxg2': 'Black’s queen raids g2. White’s queen checks on f7, forces the king to d8 and takes the bishop on f8 with mate.',
  'Qd5 Nxe4': 'The knight grabs a pawn while White’s queen has a route to the back rank. The block on d8 gives White a second capture with mate.',
  'Bh3 gxh3': 'Taking the bishop with the g-pawn opens the diagonal from h4 to the white king. The knight can capture the same bishop while keeping that diagonal closed.'
};
let active, path, index, controls;
function button(parent, label, action) {
  const b = document.createElement('button');
  b.textContent = label; b.onclick = action; parent.append(b); return b;
}
function draw() {
  const frame = path[index];
  const board = el('board');
  board.replaceChildren();
  board.setAttribute('aria-label', frame.label + ', board ' + frame.board);
  const cells = frame.board.replaceAll('/', '').replace(/[1-8]/g, n => ' '.repeat(Number(n)));
  [...cells].forEach((piece, i) => {
    const rank = 7 - Math.floor(i / 8), file = i % 8;
    const cell = document.createElement('span');
    cell.className = 'sq' + ((rank + file) % 2 === 0 ? ' dark' : '') +
      (piece !== ' ' && piece === piece.toUpperCase() ? ' white' : '') +
      (frame.squares.includes(rank * 8 + file) ? ' mark' : '');
    cell.textContent = glyphs[piece.toLowerCase()] || '';
    if (file === 0 || rank === 0) {
      const coord = document.createElement('small');
      coord.textContent = (file === 0 ? String(rank + 1) : '') + (rank === 0 ? 'abcdefgh'[file] : '');
      cell.append(coord);
    }
    board.append(cell);
  });
  el('caption').textContent = frame.label;
  el('prev').disabled = index === 0; el('next').disabled = index === path.length - 1;
  controls.forEach(([b, f]) => b.setAttribute('aria-pressed', String(f === frame)));
}
function show(i) {
  active = traps[i]; controls = [];
  const t = active, base = [...t.history, t.offer];
  const line = [...base,t.bait,t.attack,...(t.defenses[0] || [])];
  function step(parent, frames, pos) {
    const f = frames[pos];
    const b = button(parent, f.label, () => {path = frames; index = pos; draw();});
    controls.push([b,f]);
  }
  function branch(title, safe=false) {
    const block = document.createElement('div');
    block.className = safe ? 'choice escape' : 'choice';
    const heading = document.createElement('strong'); heading.textContent = title;
    const moves = document.createElement('div'); moves.className = 'row';
    block.append(heading,moves); el('branches').append(block); return moves;
  }
  el('branches').replaceChildren(); el('history').replaceChildren();
  el('title').textContent = t.name + ' · ' + t.offer.label;
  const sans = [t.offer,t.bait].map(f => f.label.replace(/^\d+[.…]/,'')).join(' ');
  el('note').textContent = notes[sans] || ('After ' + t.bait.label + ', ' + t.attack.label +
      (t.depth === 1 ? ' ends the game immediately.' : ' forces mate on the next turn.'));
  step(branch('The offer'), line, base.length-1);
  const take = branch('Take the bait · mate in ' + (t.depth === 1 ? 'one' : 'two'));
  step(take,line,base.length); step(take,line,base.length+1);
  t.defenses.forEach(pair => {
    const row = document.createElement('div'); row.className = 'row'; take.parentNode.append(row);
    const variation = [...base,t.bait,t.attack,...pair];
    step(row,variation,variation.length-2); step(row,variation,variation.length-1);
  });
  const safe = [...base,t.escape]; step(branch('Escape this horizon',true),safe,safe.length-1);
  t.history.forEach((_,k) => step(el('history'),line,k));
  path = line; index = base.length-1; draw();
}
traps.forEach((t,i) => el('pick').add(new Option(t.name + ' · ' + t.offer.label + ' / ' + t.bait.label,i)));
el('pick').onchange = e => show(Number(e.target.value));
el('prev').onclick = () => {index--; draw();}; el('next').onclick = () => {index++; draw();};
show(0);
