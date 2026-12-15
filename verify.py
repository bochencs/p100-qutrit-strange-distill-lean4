
import hashlib
import itertools
import json
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(condition, message="Certificate check failed"):
    if not condition:
        raise ValueError(message)


def hygiene():
    files = [ROOT / 'P100.lean', *sorted((ROOT / 'P100').glob('*.lean'))]
    source = (ROOT / 'P100/Foundation.lean').read_text()
    forbidden = r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|extern|implemented_by)\b"
    report = (ROOT / "lean_verification_output.txt").read_text()
    require('Lean (version 4.35.0,' in report)
    require(not re.search(r'warning:|error:|sorryAx|failed', report, re.I))
    modules = {'.'.join(path.relative_to(ROOT).with_suffix('').parts) for path in files}
    require(sorted(re.findall(r'^replaying (\S+)$', report, re.M)) == sorted(modules), 'Replay coverage')
    audits = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", report))
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for path in files:
        text = path.read_text()
        require(not re.search(forbidden, text), f'Forbidden proof shortcut: {path.name}')
        prefix = 'P100.' if path.name == 'Foundation.lean' else 'P100.Exact.'
        for name in re.findall(r'^#print axioms ([\w.]+)', text, re.M):
            require(prefix + name in audits, name)
    for name, dependencies in audits.items():
        require(set(dependencies.split(', ')) <= allowed, name)
    for name in ('jsonBinding', 'jsonVerified', 'binaryClosure', 'ternaryClosure',
                 'stabilizerClosure', 'treeClosure', 'obstruction', 'fidelityCeiling', 'noDistillation', 'sharp',
                 'projectedRank', 'projectedTree', 'cliffordObstruction', 'cliffordCeiling', 'cliffordNoLimit',
                 'allArities', 'invariantCone', 'arbitraryDepth', 'sharpCeiling', 'noSequence',
                 'stabilizerExpansion', 'krausWigner', 'MatrixTree.transfer', 'matrixInvariant',
                 'postselectedCeiling', 'sharpObstruction', 'impossibleLimit'):
        require('P100.Exact.' + name in audits, name)
    require("Build completed successfully" in report)
    rows = re.findall(r"^  !\[([^\]]+)\]", source, re.M)
    require([[int(entry) for entry in row.split(',')] for row in rows] == SEEDS)
    print(f'{len(files)} modules replayed; {len(audits)} theorem reports checked')


def integrity():
    manifest = ROOT / 'SHA256SUMS'
    paths = set()
    for line in manifest.read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        require(not path.is_symlink() and path.resolve().is_relative_to(ROOT) and path.is_file(), name)
        require(name not in paths and hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
        paths.add(name)
    def inventory(directory):
        for path in directory.iterdir():
            relative = path.relative_to(ROOT)
            require(not path.is_symlink(), str(relative))
            if path == ROOT / '.git' and (path.is_dir() or path.is_file()):
                continue
            if relative.parts[0] != 'trace' and path.name in {'.lake', '__pycache__'}:
                continue
            if path.is_dir():
                require(relative.parts[0] != 'trace' or path == ROOT / 'trace', str(relative))
                yield from inventory(path)
            elif path != manifest and path != ROOT / 'trace/verification.jsonl':
                yield str(relative)
            else:
                require(path.is_file(), str(relative))

    expected = set(inventory(ROOT))
    require(paths == expected, 'Manifest coverage')
    print(f'{len(paths)} package digests checked')


def generated_sources():
    import binary
    import generate
    import triples
    for module in (generate, binary, triples):
        for name, lines in module.sources():
            require((ROOT / 'P100' / (name + '.lean')).read_text() == '\n'.join(lines) + '\n', name)
    print('Ray, certificate, binary and ternary proof tables match their generators')


SEEDS = [
    [1] * 3 + [0] * 6,
    [-8] + [7] * 8,
    [6, -3, -3] + [14] * 6,
    [-6, 3, 3] + [14] * 6,
    [54, -21, -21] + [49] * 6,
    [133, 133, -242] + [343] * 6,
    [122, -28, -28] + [77] * 3 + [152] * 3,
    [1435, 245, 245] * 2 + [1696, 1736, 1736],
    [-609, 1266, -609] + [2401] * 6,
    [294, 294, -456] + [539] * 3 + [1064] * 3,
    [5243, 343, 343] * 2 + [7718, 7693, 7693],
    [2588, -1162, -1162] + [3773] * 3 + [7448] * 3,
]


def permutations():
    for aa, bb, cc, dd, shift, offset in itertools.product(range(3), repeat=6):
        if (aa * dd - bb * cc) % 3 == 1:
            yield tuple(3 * ((aa * row + bb * col + shift) % 3)
                        + (cc * row + dd * col + offset) % 3
                        for row, col in itertools.product(range(3), repeat=2))


GROUP = list(permutations())
RAYS = sorted({tuple(seed[index] for index in perm) for seed in SEEDS for perm in GROUP})


def multiply(left, right):
    result = []
    for start in (0, 3, 6):
        low, mid, high = left[start:start + 3]
        first, second, third = right[start:start + 3]
        result.extend((low*first + mid*third + high*second,
                       low*second + mid*first + high*third,
                       low*third + mid*second + high*first))
    return tuple(result)


def targets():
    products = {}
    for first, second in itertools.combinations_with_replacement(range(len(RAYS)), 2):
        left, right = RAYS[first], RAYS[second]
        row = multiply(left, right)
        if any(row):
            require(sum(row) > 0)
            products[row] = (first, second, None)
    yield from reduce_outputs(products)


def reduce_outputs(products):
    while products:
        sample = next(iter(products))
        orbit = {tuple(sample[index] for index in perm): perm for perm in GROUP}
        row = min(orbit)
        yield row, products[sample], orbit[row]
        for item in orbit:
            products.pop(item, None)


def add(one, two):
    return 3 * ((one//3 + two//3) % 3) + (one%3 + two%3) % 3


def neg(one):
    return 3 * ((-(one//3)) % 3) + (-one) % 3


def triples():
    states = [{tuple(seed[idx] for idx in perm) for perm in GROUP} for seed in SEEDS[1:]]
    for first, seed in enumerate(SEEDS[1:]):
        left = tuple(seed)
        stabilizer = [perm for perm in GROUP if tuple(left[idx] for idx in perm) == left]
        for second in range(first, len(states)):
            remaining = states[second].copy()
            while remaining:
                right = min(remaining)
                remaining.difference_update(
                    tuple(right[perm[add(idx, delta)]] for idx in range(9))
                    for perm in stabilizer for delta in range(9))
                for third in range(second, len(states)):
                    for last in sorted(states[third]):
                        yield left, right, last


def ternary_targets():
    table = [[(point, add(point, neg(out)), neg(add(point, out)))
              for point in range(9)] for out in range(9)]
    lines = [[tuple(pos for pos in range(9) if (aa*(pos//3)+bb*(pos%3)) % 3 == offset)
              for offset in range(3)] for aa, bb in [(1, 0), (0, 1), (1, 1), (1, 2)]]
    unique = {}
    indices = {ray: index for index, ray in enumerate(RAYS)}
    count = 0
    for left, right, last in triples():
        count += 1
        row = tuple(sum(left[one]*right[two]*last[three] for one, two, three in part)
                    for part in table)
        if not any(row):
            continue
        require(sum(row) > 0)
        minima = [min(sum(row[index] for index in line) for line in group) for group in lines]
        if min(minima) < 0 or sum(minima) < sum(row):
            unique[row] = (indices[left], indices[right], indices[last])
    print(f'{count} ternary representatives tested before output reduction')
    yield from reduce_outputs(unique)


def identities(rows, name):
    data = json.loads(Path(__file__).with_name(name).read_text())
    require(len(rows) == len(data))
    for (row, _, _), (scale, terms) in zip(rows, data):
        require(type(scale) is int and scale > 0)
        total = [0] * 9
        for index, factor in terms:
            require(type(index) is int and 0 <= index < len(RAYS))
            require(type(factor) is int and factor > 0)
            for pos, value in enumerate(RAYS[index]):
                total[pos] += factor * value
        require(total == [scale * value for value in row])


def verify():
    integrity()
    hygiene()
    require(len(RAYS) == 633)
    require(len(set(GROUP)) == 216)
    require(SEEDS[0] == [1, 1, 1, 0, 0, 0, 0, 0, 0])
    require(SEEDS[1] == [-8] + [7] * 8)
    require(all(sum(ray) > 0 and 6 * min(ray) >= -sum(ray) for ray in RAYS))
    ray_set = set(RAYS)
    require(all(tuple(ray[3*(idx//3)+(-idx)%3] for idx in range(9)) in ray_set for ray in RAYS))
    rows = sorted(targets())
    require(len(rows) == 853)
    identities(rows, 'cone.json')
    print(f'{len(SEEDS)} seeds; {len(RAYS)} rays; {math.comb(len(RAYS)+1, 2)} unordered pairs')
    print(f'{len(rows)} binary product orbits verified by integer identities')
    extra = sorted(ternary_targets())
    require(len(extra) == 1338)
    identities(extra, 'ternary.json')
    print(f'{len(extra)} additional ternary orbits verified by integer identities')
    generated_sources()
    print('PASS: minimum normalized Wigner entry >= -1/6; Strange fidelity <= 3/4')


if __name__ == '__main__':
    verify()
