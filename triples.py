import itertools
import json
from verify import ROOT, RAYS, GROUP, triples, ternary_targets, add, neg, require
from binary import reorder


def products():
    table = [[(point,add(point,neg(pos)),neg(add(point,pos))) for point in range(9)] for pos in range(9)]
    indices = {row:key for key,row in enumerate(RAYS)}
    data = json.loads((ROOT/'ternary.json').read_text())
    certs = {}
    for (row,_,_), (scale,terms) in zip(sorted(ternary_targets()),data):
        for perm in GROUP:
            certs.setdefault(reorder(row,perm),(scale,terms,perm))
    for (left,right), group in itertools.groupby(triples(),lambda triple:triple[:2]):
        keys,proofs = [],[]
        for _,_,last in group:
            out = tuple(sum(left[one]*right[two]*last[three] for one,two,three in part) for part in table)
            keys.append(indices[last])
            if out not in certs:
                proofs.append('none')
            else:
                scale,terms,perm = certs[out]
                proofs.append(f'some ({scale},['+','.join(f'({indices[reorder(RAYS[idx],perm)]},{weight})'
                                                    for idx,weight in terms)+'])')
        yield indices[left],indices[right],keys,proofs


def sources():
    header = ['@[expose] public section','namespace P100.Exact','set_option maxHeartbeats 0',
              'set_option maxRecDepth 8192']
    sets = {}
    rows = []
    for num,(lhs,rhs,keys,proofs) in enumerate(products()):
        key = len(keys)
        sets[key] = keys
        rows.append((lhs,rhs,key,proofs))
    yield 'Tails',['module','public import P100.Lines']+header+[
        f'def tail{key} : List ℕ := {keys}' for key,keys in sets.items()]+['end P100.Exact']
    for num,(lhs,rhs,key,proofs) in enumerate(rows):
        yield f'Test{num}', ['module','public import P100.Tails'] + header + [
            f'def tripleRow{num} : List (Option Decomp) := [',',\n'.join(proofs)+']',
            f'theorem triples{num} : checkThirds {lhs} {rhs} tail{key} tripleRow{num} = true := by decide +kernel',
            'end P100.Exact']


if __name__ == '__main__':
    for name, lines in sources():
        require((ROOT / 'P100' / (name + '.lean')).read_text() == '\n'.join(lines) + '\n', name)
