import json
from verify import ROOT, RAYS, targets, ternary_targets, require


def table(items):
    return '![' + ','.join(map(str, items)) + ']'


def lookup(rows, value=lambda idx: 'v' + str(idx)):
    if len(rows) == 1:
        return value(rows[0])
    middle = len(rows) // 2
    return f'(if idx < {rows[middle]} then {lookup(rows[:middle], value)} else {lookup(rows[middle:], value)})'


def sources():
    lines = ['module', 'public import P100.Foundation', '@[expose] public section',
             'namespace P100.Exact', 'abbrev Row := Fin 9 → ℤ']
    for index, ray in enumerate(RAYS):
        lines.append(f'def v{index} : Row := {table(ray)}')
    lines.append(f'def ray (idx : ℕ) : Row := {lookup(range(len(RAYS)))}')
    lines.append('end P100.Exact')
    yield 'Rays', lines
    moves = [(3,4,5,6,7,8,0,1,2), (0,3,6,1,4,7,2,5,8),
             (0,1,2,4,5,3,8,6,7), (0,2,1,3,5,4,6,8,7)]
    lines = ['module', 'public import P100.Rays', '@[expose] public section',
             'namespace P100.Exact', 'set_option maxHeartbeats 0',
             'abbrev Id := Fin 633',
             'def move : Fin 4 → Fin 9 → Fin 9 := ' + table(map(table, moves))]
    for number, perm in enumerate(moves):
        redirects = [RAYS.index(tuple(row[key] for key in perm)) for row in RAYS]
        lines.append(f'def redirect{number} (idx : ℕ) : Id := ' +
                     lookup(range(633), lambda idx: str(redirects[idx])))
    lines += ['def redirect := ![redirect0,redirect1,redirect2,redirect3]',
              'theorem action : ∀ (gen : Fin 4) (idx : Id) (pos : Fin 9),',
              '    ray idx (move gen pos) = ray (redirect gen idx) pos := by decide +kernel',
              'theorem bounds : ∀ (idx : Id) (pos : Fin 9),',
              '    -(∑ key, ray idx key) ≤ 6 * ray idx pos := by decide +kernel',
              'theorem saturate (idx : ℕ) (large : 633 ≤ idx) : ray idx = ray 632 := by',
              '  unfold ray']
    low = 0
    while low < 632:
        low = (low + 633) // 2
        lines.append(f'  rw [ite_eq_right (show ¬idx < {low} by omega)]')
    lines += ['  rfl', 'end P100.Exact']
    yield 'Actions', lines
    names = []
    for prefix, rows, file in [('Binary', sorted(targets()), 'cone.json'),
                               ('Ternary', sorted(ternary_targets()), 'ternary.json')]:
        data = json.loads((ROOT / file).read_text())
        require(len(rows) == len(data))
        for start in range(0, len(rows), 100):
            name = prefix + str(start // 100)
            names.append(name)
            lines = ['module', 'public import P100.Check', '@[expose] public section',
                     'namespace P100.Exact', 'set_option maxHeartbeats 0',
                     f'def batch{name} : List Entry := [']
            entries = []
            for (_, (left, right, last), perm), (scale, terms) in zip(
                    rows[start:start+100], data[start:start+100]):
                tail = 'none' if last is None else f'some {last}'
                witness = ','.join(f'({idx},{factor})' for idx, factor in terms)
                entries.append(f'  ⟨{left},{right},{tail},{table(perm)},{scale},[{witness}]⟩')
            lines.extend([',\n'.join(entries) + ']',
                          f'theorem valid{name} : batch{name}.all Entry.check = true := by decide +kernel',
                          'end P100.Exact'])
            yield name, lines
    lines = ['module'] + ['public import P100.' + name for name in names]
    lines.extend(['@[expose] public section', 'namespace P100.Exact',
                  'def entries := ' + ' ++ '.join('batch' + name for name in names),
                  'theorem verified : entries.all Entry.check = true := by',
                  '  simp only [entries, List.all_append, Bool.true_and, ' +
                  ', '.join('valid' + name for name in names) + ']', 'end P100.Exact'])
    yield 'Data', lines


if __name__ == '__main__':
    for name, lines in sources():
        require((ROOT / 'P100' / (name + '.lean')).read_text() == '\n'.join(lines) + '\n', name)
