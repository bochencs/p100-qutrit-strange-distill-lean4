module
public import P100.Check
@[expose] public section
namespace P100.Exact
set_option maxHeartbeats 0
def firsts : List ℕ := [0, 4, 16, 18, 24, 26, 32, 33, 36, 38, 52, 53, 60, 61, 62, 65, 67, 73, 75, 245, 251, 252, 257, 333, 339, 345, 346]
def seconds : List ℕ := [0, 1, 4, 5, 10, 11, 16, 18, 19, 24, 25, 26, 29, 32, 33, 36, 37, 38, 40, 46, 48, 52, 53, 56, 60, 61, 62, 65, 67, 68, 73, 74, 75, 84, 87, 88, 94, 99, 102, 141, 142, 147, 148, 165, 167, 171, 187, 190, 193, 202, 215, 216, 239, 241, 245, 248, 251, 252, 257, 259, 269, 271, 287, 288, 297, 298, 303, 304, 327, 330, 333, 336, 339, 341, 345, 346, 357, 358, 369, 370, 390, 393, 423, 426, 430, 445, 466, 511, 514, 519, 522, 534, 537, 561, 591, 594, 615]
abbrev Decomp := ℕ × List (ℕ × ℕ)
def testPair (lhs rhs : ℕ) (cert : Decomp) :=
  (Entry.mk lhs rhs none id cert.1 cert.2).check
def testRow (lhs : ℕ) : List ℕ → List Decomp → Bool
  | [], [] => true
  | rhs :: more, cert :: rest => testPair lhs rhs cert && testRow lhs more rest
  | _, _ => false
end P100.Exact
