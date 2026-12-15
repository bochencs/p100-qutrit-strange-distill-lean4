module
public import P100.Triple
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

abbrev Gen := Fin 5
def axis (gen : Gen) : Fin 4 := ![0,0,1,2,3] gen
def leftMap (gen : Gen) : Point → Point := if gen = 1 then id else move (axis gen)
def rightMap (gen : Gen) : Point → Point := if gen = 0 then id else move (axis gen)
def outMap (gen : Gen) : Point → Point :=
  if gen = 1 then move 0 ∘ move 0 else move (axis gen)
def undo (gen : Gen) : Point → Point :=
  ![move 0 ∘ move 0, move 0, move 1, move 2 ∘ move 2, move 3] gen

theorem covariance (gen : Gen) (left right last : Coordinates) :
    triple (left ∘ leftMap gen) (right ∘ rightMap gen) (last ∘ move (axis gen)) =
      triple left right last ∘ outMap gen := by
  have bij : ∀ key : Gen, Function.Bijective (leftMap key) := by
    intro key
    apply Finite.injective_iff_bijective.mp
    unfold Function.Injective
    revert key
    decide +kernel
  have table : ∀ key pos point,
      rightMap key (subPoint point pos) = subPoint (leftMap key point) (outMap key pos) ∧
      move (axis key) (third point pos) = third (leftMap key point) (outMap key pos) := by
    decide +kernel
  funext pos
  unfold triple
  conv => rhs; rw [Function.comp_apply, ← Equiv.sum_comp (Equiv.ofBijective _ (bij gen))]
  apply Finset.sum_congr rfl
  intro point _
  simp only [Function.comp_apply, (table gen pos point).1, (table gen pos point).2,
    Equiv.ofBijective_apply]

def vec (idx : Id) := liftRow (ray idx)
def Good (lhs rhs last : Id) := Hull (triple (vec lhs) (vec rhs) (vec last))
def stepL (gen : Gen) (idx : Id) := if gen = 1 then idx else redirect (axis gen) idx
def stepR (gen : Gen) (idx : Id) := if gen = 0 then idx else redirect (axis gen) idx
def stepT (gen : Gen) (idx : Id) := redirect (axis gen) idx

theorem vecMove (gen : Fin 4) (idx : Id) : vec (redirect gen idx) = vec idx ∘ move gen := by
  funext pos
  simp only [vec, liftRow, Function.comp_apply, action]

theorem backward (gen : Gen) {lhs rhs last}
    (good : Good (stepL gen lhs) (stepR gen rhs) (stepT gen last)) : Good lhs rhs last := by
  have inv : outMap gen ∘ undo gen = id := by clear good; funext pos; revert gen pos; decide +kernel
  have kept : Preserves (undo gen) := by
    fin_cases gen
    · exact fun {_} inside => moveHull 0 (moveHull 0 inside)
    · exact moveHull 0
    · exact moveHull 1
    · exact fun {_} inside => moveHull 2 (moveHull 2 inside)
    · exact moveHull 3
  have first : vec (stepL gen lhs) = vec lhs ∘ leftMap gen := by
    unfold stepL leftMap; split <;> first | rfl | exact vecMove _ _
  have second : vec (stepR gen rhs) = vec rhs ∘ rightMap gen := by
    unfold stepR rightMap; split <;> first | rfl | exact vecMove _ _
  unfold Good stepT at good
  rw [first, second, vecMove, covariance] at good
  have result := kept good
  rw [Function.comp_assoc, inv] at result
  exact result

def walk (step : Gen → Id → Id) (path : List Gen) (idx : Id) := path.foldl (fun acc gen => step gen acc) idx

theorem rewind (path : List Gen) {lhs rhs last}
    (good : Good (walk stepL path lhs) (walk stepR path rhs) (walk stepT path last)) :
    Good lhs rhs last := by
  induction path generalizing lhs rhs last with
  | nil => exact good
  | cons gen rest ih => exact backward gen (ih good)

def opposite (idx : Id) := redirect 1 (redirect 3 (redirect 1 (redirect 3 idx)))

theorem swapLeft {lhs rhs last} (good : Good rhs lhs last) : Good lhs rhs last := by
  unfold Good
  rw [exchange, show pointNeg = flip by funext pos; revert pos; decide]
  exact flip_ok good

theorem swapRight {lhs rhs last} (good : Good (opposite lhs) last rhs) : Good lhs rhs last := by
  unfold Good at *
  rw [switch]
  unfold opposite at good
  simp only [vecMove] at good
  have eq : move 3 ∘ move 1 ∘ move 3 ∘ move 1 = pointNeg := by funext pos; revert pos; decide
  simp only [Function.comp_assoc, eq] at good
  exact good

end P100.Exact
