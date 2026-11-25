#!/usr/bin/env python3
"""Split the one-file slice NonSoficSlice.lean into two modules below 10,000 lines.

usage: split_slice.py SLICE_DIR [SPLIT_LINE]

The split is made between two top-level namespace blocks inside
`noncomputable section` / `namespace SoficGroups`, where no `open`, `universe`
or `variable` command is in scope.  Part1 gets lines 1..SPLIT_LINE-1 and the two
closing `end`s; Part2 gets the standard header and lines SPLIT_LINE+1.. .
The root module NonSoficSlice imports both parts, so importers are unchanged.
The unsplit file is kept as NonSoficSlice.unsplit.lean.txt outside SLICE_DIR.
"""
import sys, os, hashlib, json
d = sys.argv[1]
split = int(sys.argv[2]) if len(sys.argv) > 2 else 5577
src = os.path.join(d, 'NonSoficSlice.lean')
text = open(src, encoding='utf-8').read()
lines = (text.rstrip('\n') + '\n').split('\n')
assert lines[0] == 'module'
assert lines[split - 1] == '', repr(lines[split - 1])          # blank separator line
assert lines[split - 2].startswith('end '), lines[split - 2]
assert lines[split].startswith('namespace '), lines[split]
assert lines[-1] == '' and lines[-2] == 'end' and lines[-4] == 'end SoficGroups'
note1 = ('/-!\nPart 1 of the slice of `NonSoficGroup.lean` (openai/ten-proofs, Apache-2.0); see\n'
         '`provenance/`.  The slice was one file of %s lines; it is cut here, between two\n'
         'top-level namespace blocks, only to respect the 10,000-line limit per file.\n-/\n' % '{:,}'.format(text.count('\n')))
note2 = note1.replace('Part 1', 'Part 2')
head_end = lines.index('@[expose] public section')
part1 = lines[:head_end] + note1.split('\n') + lines[head_end:split - 1] + ['', 'end SoficGroups', '', 'end', '']
part2 = (['module', '', 'public import NonSoficSlice.Part1', ''] + note2.split('\n') +
         ['@[expose] public section', '', 'noncomputable section', '', 'namespace SoficGroups', ''] + lines[split:])
root = ['module', '', 'public import NonSoficSlice.Part1', 'public import NonSoficSlice.Part2', '',
        '/-!', 'The slice of `NonSoficGroup.lean` (openai/ten-proofs, Apache-2.0) used by this',
        'development, in two parts.  See `provenance/`.', '-/', '']
os.makedirs(os.path.join(d, 'NonSoficSlice'), exist_ok=True)
backup = os.path.join(os.path.dirname(os.path.dirname(d.rstrip('/'))), 'NonSoficSlice.unsplit.lean.txt')
open(backup, 'w', encoding='utf-8').write(text)
out = {}
for name, ls in (('NonSoficSlice/Part1.lean', part1), ('NonSoficSlice/Part2.lean', part2), ('NonSoficSlice.lean', root)):
    s = '\n'.join(ls)
    open(os.path.join(d, name), 'w', encoding='utf-8').write(s)
    out[name] = {'lines': s.count('\n'), 'sha256': hashlib.sha256(s.encode()).hexdigest()}
rec = {'unsplit_sha256': hashlib.sha256(text.encode()).hexdigest(), 'unsplit_lines': text.count('\n'),
       'split_after_line': split - 1, 'first_line_of_part2_body': split + 1, 'outputs': out}
print(json.dumps(rec, indent=1))
