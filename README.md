# Problem 100: a sharp obstruction for qutrit stabilizer trees

For independent depolarized Strange inputs with individual noise in `[3/8,1]`,
every nonzero output of a finite one-qutrit-message tree of arity at most
three has normalized Strange fidelity at most **3/4**. The endpoint is
attained. This rules out convergence to fidelity one even across a sequence
of different trees. It is not an obstruction to arbitrary block protocols.

The 633-ray invariant cone construction and the unchanged integer witnesses
`cone.json` and `ternary.json` come from accepted Physics Commons issue
**#784** (`bochencs/frontier-p100-binary-closure`). This package provides the
complete machine-checked Lean 4.35.0 formalization: 293 modules and 471
theorems with no `sorry`. It covers the full complex Kraus-matrix endpoint,
binary and ternary tree closure at arbitrary depth, and kernel-checked
orbit and facet certificates.

## Inspect the statement

Import `P100.Obstruction` and open `P100.Exact`. The main theorem is
`sharpObstruction`: its quantifier ranges over nonzero **complex matrices**
produced by `MatrixTree`, and the conclusion bounds the fidelity of the
trace-normalized output. `postselectedCeiling` also proves positive trace
and closure under normalization. `impossibleLimit` rules out a sequence
approaching fidelity one. The Kraus condition `StabilizerKraus` is an
equality of Choi outer products to scaled sums of commuting Weyl operators,
not a cone-preservation assumption. `stabilizerExpansion` proves the
finite Fourier identity and `krausWigner` derives the contraction from
actual matrix multiplication on independent inputs.

For the phase-space formulation see `P100.Result`, `Experiment`,
`invariantCone`, `arbitraryDepth`, `sharpCeiling` and `noSequence`.
The unified model allows every arity from zero to three, arbitrary finite
acceptance mixtures, and normalization at any nonzero node. Related results:

- `P100.lean`: `stabilizerClosure`, `treeClosure`, `obstruction`,
  `fidelityCeiling`, `noDistillation`, `sharp` and `necessaryWidth`.
- `P100/Protocols.lean`: `cliffordObstruction`, `cliffordCeiling`,
  `cliffordNoLimit` and `sharpProtocol` for the explicit affine symplectic
  Clifford model, with an arbitrary number of auxiliary syndrome coordinates.

The phase-space model uses a refined Choi tensor. `Arity.lean` proves that
operations with fewer than three inputs can be padded to three by adding
line states, with exactly the same contraction. Input momenta are reversed
at contraction. A branch may use
an arbitrary affine symplectic transformation of a stabilizer preparation,
condition on any computational syndrome and sum over unobserved momenta.
The proof also handles all distinct commuting four-site label arrays, not
only a particular list of gates. `Tree` and `Protocol` are inductive finite
trees, not recursion with a depth cutoff. Addition and nonnegative scaling
model accepting multiple refined histories and weighting their outputs.
Classical choices can differ across histories; no shared quantum wire joins
disjoint children. Normalization is handled after conditioning.

`Wigner.lean` defines the single-site transform on complex matrices, proves
its value on the actual noisy source and relates the origin to matrix
fidelity. The independent operational definition of a Clifford in
`Clifford.lean` is its affine symplectic action. The matrix formulation
uses the intrinsic stabilizer Choi criterion, not a compiler for a gate-list
language. No assertion identifies an arbitrary `Code`
from the separate matrix benchmark with a bounded-width tree. The optional
intrinsic Schmidt-cut criterion of the original argument is not a Lean
theorem here.

## Reproduce

Use the pinned Lean 4.35.0 toolchain, Mathlib revision in `lake-manifest.json`,
Python 3.9 or later, and a clean copy of this directory. From its root:

```sh
python3 -B verify.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
LEAN_NUM_THREADS=4 lake env leanchecker --verbose P100
```

`leanchecker` treats `P100` as a prefix. The supplied transcript combines
the build with verbose replay of the main modules and the additional
projection, protocol, arity and matrix modules. Every project module must occur once in
the replay list. The finite reductions are computationally substantial;
allow ample time and memory. Use a fresh build after changing either JSON
file because a cached module need not notice an external input change.

`verify.py` uses only the standard library. It verifies the release manifest,
audits the recorded module coverage and axiom reports, recomputes the
integer witnesses and compares the generated source tables. It does not
invoke Lean or substitute for replay. For the paper run `pdflatex` twice
on `main.tex` in a separate build directory. `SHA256SUMS` covers every
distributed file except itself; generated build directories are not part
of the release. The unexpected-file check allows two checkout exceptions:
root `.git/` metadata (or the root `.git` file in a worktree) and the exact
runtime file `trace/verification.jsonl`. The `trace/` directory may be empty
or contain only that file. No other trace entries or symlinks are allowed.

## Proof map

1. `Foundation` retains the matrix benchmark. `Invariant` constructs
   `Hull` on the 633 actual rays and proves the entry bound and input
   inclusion. The larger permutation cone in `Foundation` is not used for
   closure.
2. `Payload` reads both JSON files, reifies the natural-number lists and
   proves equality to the scales and terms of `Data.entries`. `verified`
   checks every scaled integer equality on all nine coordinates. The JSON
   parser supplies data, not a proof of any identity.
3. `BinaryClosure` lifts exact binary tests by bilinearity. `LineSound`,
   `Frame`, `Families`, `Routes`, `Solved` and `Closure` prove the ternary
   result, including orbit coverage and the line-mixture shortcut.
4. `Plane`, `Graph`, `Templates`, `Classification`, `Overlap`, `Components`
   and `AllGraphs` cover all 729 weighted graphs. `Isotropy` and `Stabilizer`
   reduce arbitrary four-site commuting labels to those graphs.
5. `Projection` proves the postselected dimension by rank and annihilator
   bounds. `Postselection` proves the fiber multiplicity formula, including
   the impossible-outcome case. `Clifford`, `Trees` and the entry points
   turn these local results into the obstruction.
6. `PhasePoint`, `Kraus`, `Weyl` and `Pauli` derive the matrix-to-array
   identities. `MatrixTree`, `Conditioning` and `Obstruction` prove the
   result for complex Kraus trees, including Hermiticity, nonzero success,
   sharpness and exclusion of a limiting sequence.

The numerical decisions are kernel reductions. No external solver result
or executable arithmetic oracle is a proof premise. The axiom reports for
the endpoint theorems use only `propext`, `Classical.choice` and `Quot.sound`.
