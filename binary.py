import json
import itertools
from verify import ROOT, GROUP, RAYS, require, targets, multiply
from generate import lookup, table


def shift(shear, offset, sign, row):
    return tuple(3*((sign*(pos//3)+row)%3) + (pos*sign + shear*(pos//3)+offset)%3
                 for pos in range(9))


def reorder(row, perm):
    return tuple(row[key] for key in perm)


def orbits(full):
    pool = {}
    reps = []
    for key, ray in enumerate(RAYS):
        if ray in pool:
            continue
        reps.append(key)
        for shear, offset, sign, row in itertools.product(range(3), range(3),
                [1,-1] if full else [1], range(3) if full else [0]):
            perm = reorder(shift(shear,offset,1,0), shift(0,0,sign,row))
            pool[reorder(ray,perm)] = (key,shear,offset,int(sign<0),row)
    return reps, [pool[ray] for ray in RAYS]


def sources():
    first, left = orbits(True)
    second, right = orbits(False)
    header = ['@[expose] public section','namespace P100.Exact','set_option maxHeartbeats 0']
    base = ['module','public import P100.Check'] + header
    base += [f'def firsts : List ℕ := {first}',f'def seconds : List ℕ := {second}',
             'abbrev Decomp := ℕ × List (ℕ × ℕ)',
             'def testPair (lhs rhs : ℕ) (cert : Decomp) :=',
             '  (Entry.mk lhs rhs none id cert.1 cert.2).check',
             'def testRow (lhs : ℕ) : List ℕ → List Decomp → Bool',
             '  | [], [] => true',
             '  | rhs :: more, cert :: rest => testPair lhs rhs cert && testRow lhs more rest',
             '  | _, _ => false','end P100.Exact']
    yield 'Pairs',base
    certs = {(0,)*9:'(1,[])'}
    indices = {ray:idx for idx,ray in enumerate(RAYS)}
    for (row,_,_), (scale,terms) in zip(sorted(targets()),json.loads((ROOT/'cone.json').read_text())):
        for perm in GROUP:
            out = reorder(row,perm)
            if out in certs:
                continue
            certs[out] = f'({scale},['+','.join(f'({indices[reorder(RAYS[idx],perm)]},{weight})'
                                                   for idx,weight in terms)+'])'
    for key in first:
        data = [certs[multiply(RAYS[key],RAYS[rhs])] for rhs in second]
        yield f'Pair{key}', ['module','public import P100.Pairs'] + header + [
            f'def proofRow{key} : List Decomp := [',',\n'.join(data)+']',
            f'theorem row{key} : testRow {key} seconds proofRow{key} = true := by decide +kernel',
            'end P100.Exact']
    lines = ['module','public import P100.Invariant','public import P100.Pairs'] + header
    for name,items,reps in [('first',left,'firsts'),('second',right,'seconds')]:
        lines.append(f'def {name}Info (idx : ℕ) : ℕ × Fin 3 × Fin 3 × Bool × Fin 3 := '+
            lookup(range(633),lambda key:str(items[key]).replace(', 1, ', ', 1, ').rsplit(',',2)[0]+
                (',true,' if items[key][3] else ',false,')+str(items[key][4])+')'))
    yield 'Reductions', lines+['end P100.Exact']
    yield 'PairData',['module']+['public import P100.Pair'+str(key) for key in first]+header+[
        'theorem allRows : ∀ idx ∈ firsts, ∃ cert, testRow idx seconds cert = true := by',
        '  intro idx mem','  simp only [firsts, List.mem_cons, List.not_mem_nil, or_false] at mem',
        '  rcases mem with '+' | '.join(['rfl']*len(first))]+[
        f'  · exact ⟨_, row{key}⟩' for key in first]+['end P100.Exact']


if __name__ == '__main__':
    for name, lines in sources():
        require((ROOT / 'P100' / (name + '.lean')).read_text() == '\n'.join(lines) + '\n', name)
