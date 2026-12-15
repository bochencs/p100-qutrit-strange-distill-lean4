module
public import P100.BinaryClosure
public import P100.Lines
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

abbrev Point := Fin 9
abbrev pointNeg := subPoint 0
def third (point out : Point) := subPoint (pointNeg point) out
def triple (left right last : Coordinates) (out : Point) :=
  ∑ point, left point * right (subPoint point out) * last (third point out)

theorem liftTriple (left right last : Row) :
    liftRow (ternary left right last) = triple (liftRow left) (liftRow right) (liftRow last) := by
  funext out
  simp [liftRow, ternary, triple, Fin.sum_univ_succ, third, pointNeg, add_assoc]

theorem exchange (left right last : Coordinates) :
    triple left right last = triple right left last ∘ pointNeg := by
  funext out
  let perm : Equiv.Perm Point := ⟨fun point => subPoint point out,
    fun point => subPoint point (pointNeg out),
    (by revert out; decide), (by revert out; decide)⟩
  unfold triple
  conv => rhs; rw [Function.comp_apply, ← Equiv.sum_comp perm]
  apply Finset.sum_congr rfl
  intro point _
  have facts : ∀ pos key, subPoint (subPoint key pos) (pointNeg pos) = key ∧
      third (subPoint key pos) (pointNeg pos) = third key pos := by decide +kernel
  dsimp [perm]
  rw [(facts out point).1, (facts out point).2, mul_comm (left point)]

theorem switch (left right last : Coordinates) :
    triple left right last = triple (left ∘ pointNeg) last right := by
  funext out
  let perm : Equiv.Perm Point := ⟨pointNeg, pointNeg, by decide, by decide⟩
  unfold triple
  conv => rhs; rw [← Equiv.sum_comp perm]
  apply Finset.sum_congr rfl
  intro point _
  have eq : pointNeg (pointNeg point) = point := by revert point; decide
  change _ = left (pointNeg (pointNeg point)) * last (third point out) *
    right (subPoint (pointNeg (pointNeg point)) out)
  rw [eq, mul_right_comm]

theorem lineTriple (right last : Coordinates) :
    Hull right → Hull last → Hull (triple (liftRow (ray 84)) right last) := by
  intro first second
  convert moveHull 3 (flip_ok (binaryClosure first second)) using 1
  have values : liftRow (ray 84) = ![1,1,1,0,0,0,0,0,0] := by
    funext pos
    have eq : ∀ key, ray 84 key = ![1,1,1,0,0,0,0,0,0] key := by decide +kernel
    fin_cases pos <;> simp [liftRow, eq]
  rw [values]
  funext out
  fin_cases out <;> simp [triple, Fin.sum_univ_succ, product, third, pointNeg, subPoint,
    flip, move, Fin.ofNat] <;> ring!

end P100.Exact
