module
public import P100.Pairs
@[expose] public section
namespace P100.Exact

def total (row : Row) := row 0 + row 1 + row 2 + row 3 + row 4 + row 5 + row 6 + row 7 + row 8
def least (one two three : ℤ) := min one (min two three)
def horiz (row : Row) := least (row 0 + row 1 + row 2) (row 3 + row 4 + row 5) (row 6 + row 7 + row 8)
def vert (row : Row) := least (row 0 + row 3 + row 6) (row 1 + row 4 + row 7) (row 2 + row 5 + row 8)
def diag (row : Row) := least (row 0 + row 4 + row 8) (row 1 + row 5 + row 6) (row 2 + row 3 + row 7)
def anti (row : Row) := least (row 0 + row 5 + row 7) (row 1 + row 3 + row 8) (row 2 + row 4 + row 6)

def lineTest (row : Row) : Bool := decide (0 ≤ total row ∧ 0 ≤ horiz row ∧ 0 ≤ vert row ∧
  0 ≤ diag row ∧ 0 ≤ anti row ∧ total row ≤ horiz row + vert row + diag row + anti row)

def checkThird (lhs rhs last : ℕ) (cert : Option Decomp) : Bool :=
  match cert with
  | none => lineTest (ternary (ray lhs) (ray rhs) (ray last))
  | some proof => (Entry.mk lhs rhs (some last) id proof.1 proof.2).check

def checkThirds (lhs rhs : ℕ) : List ℕ → List (Option Decomp) → Bool
  | [], [] => true
  | last :: more, cert :: rest => checkThird lhs rhs last cert && checkThirds lhs rhs more rest
  | _, _ => false

end P100.Exact
