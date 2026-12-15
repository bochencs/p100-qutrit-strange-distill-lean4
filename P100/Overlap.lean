module
public import P100.Graph
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def dot (left right : Coordinates) := ∑ key, left key * right key

theorem overlapTable : ∀ (kind : Fin 12) (idx : Id),
    0 ≤ ∑ key, ray (root kind) key * ray idx key := by decide +kernel

theorem walkDot (path : List Gen) (lhs rhs : Id) :
    dot (vec (walk stepL path lhs)) (vec (walk stepL path rhs)) = dot (vec lhs) (vec rhs) := by
  induction path generalizing lhs rhs with
  | nil => rfl
  | cons gen rest ih =>
    change dot (vec (walk stepL rest (stepL gen lhs))) (vec (walk stepL rest (stepL gen rhs))) = _
    rw [ih]
    unfold stepL
    split
    · rfl
    rw [vecMove, vecMove]
    have bij : ∀ key : Fin 4, Function.Bijective (move key) := by
      intro key; apply Finite.injective_iff_bijective.mp; unfold Function.Injective; revert key; decide +kernel
    exact Equiv.sum_comp (Equiv.ofBijective _ (bij (axis gen))) (fun key => vec lhs key * vec rhs key)

theorem positiveDot {left right} (first : Hull left) (second : Hull right) : 0 ≤ dot left right := by
  induction first with
  | add _ _ one two =>
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
    exact add_nonneg one two
  | scale weight nonneg _ ih =>
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
    exact mul_nonneg nonneg ih
  | base lhs =>
    induction second with
    | add _ _ one two =>
      simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
      exact add_nonneg one two
    | scale weight nonneg _ ih =>
      unfold dot at *
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (liftRow _ _) weight, ← Finset.mul_sum]
      exact mul_nonneg nonneg ih
    | base rhs =>
      change 0 ≤ dot (vec lhs) (vec rhs)
      rw [← walkDot (normalizePath lhs), normalizeFirst]
      unfold dot vec liftRow
      exact_mod_cast overlapTable (family lhs) (walk stepL (normalizePath lhs) rhs)

theorem nonnegative {left right} (first : Inside left) (second : Inside right) : 0 ≤ pairing left right := by
  have bound := positiveDot first second
  unfold dot at bound
  rw [planeSum] at bound
  have atPoint (fn : Plane) (row col) : flat fn (point row col) = fn row col :=
    congrFun (congrFun (reshape fn) row) col
  simp only [atPoint] at bound
  exact bound

def line : Plane := fun row _ => if row = 0 then 1 else 0
theorem lineInside : Inside line := by
  have facts : ∀ key, ray 84 key = if pos key = 0 then 1 else 0 := by decide +kernel
  unfold Inside
  convert rayHull 84 using 1
  funext key
  simp [flat, line, liftRow, facts]

def stripe : Plane := fun _ col => if col = 0 then 1 else 0
theorem stripeInside : Inside stripe := transpose lineInside
def marginal (plane : Plane) := ∑ row, plane row 0
theorem marginalNonneg {plane} (inside : Inside plane) : 0 ≤ marginal plane := by
  simpa [pairing, stripe, marginal] using nonnegative inside stripeInside

theorem weightInside {plane} (inside : Inside plane) {weight : ℝ} (nonneg : 0 ≤ weight) :
    Inside (fun row col => weight * plane row col) := Hull.scale weight nonneg inside

end P100.Exact
