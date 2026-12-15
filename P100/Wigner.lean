module
public import P100.Stabilizer
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def cosine (freq : Trit) : ℝ := if freq = 0 then 1 else -(1 / 2)
def sine (freq : Trit) : ℝ := if freq = 0 then 0 else if freq = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2

def wigner (rho : State) : Plane := fun row col =>
  let forward := rho (row - 1) (row + 1)
  let reverse := rho (row + 1) (row - 1)
  ((rho row row).re + cosine col * (forward.re + reverse.re) +
    sine col * (forward.im - reverse.im)) / 3

theorem origin_eq (rho : State) : wigner rho 0 0 = origin rho := by
  have neg : (0 : Trit) - 1 = 2 := by decide
  simp [wigner, origin, cosine, sine, neg]
  ring

theorem tritSum (fn : Trit → ℝ) : (∑ key, fn key) = fn 0 + fn 1 + fn 2 := by
  have all : (Finset.univ : Finset Trit) = {0,1,2} := by decide +kernel
  simp [all, show (0 : Trit) ≠ 1 by decide, show (0 : Trit) ≠ 2 by decide,
    show (1 : Trit) ≠ 2 by decide, add_assoc]

theorem wignerSum (rho : State) (unit : normalized rho) : (∑ key, flat (wigner rho) key) = 1 := by
  have rowSum (row) : (∑ col, wigner rho row col) = (rho row row).re := by
    rw [tritSum]
    simp [wigner, cosine, sine, show (2 : Trit) ≠ 0 by decide, show (2 : Trit) ≠ 1 by decide]
    ring
  have eq (row col) : flat (wigner rho) (point row col) = wigner rho row col :=
    congrFun (congrFun (reshape _) row) col
  rw [planeSum]
  simp only [eq, rowSum]
  rw [tritSum]
  simpa [normalized] using unit

theorem noisyGrid (noise : ℝ) : wigner (noisy noise) = grid (input noise) := by
  have trits : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = 2 := by decide +kernel
  have zero : ∀ row col, point row col = 0 ↔ row = 0 ∧ col = 0 := by decide +kernel
  funext row col
  rcases trits row with rfl | rfl | rfl <;> rcases trits col with rfl | rfl | rfl <;>
    simp only [wigner, show (0 : Trit) - 1 = 2 by decide, show (2 : Trit) + 1 = 0 by decide,
      show (2 : Trit) - 1 = 1 by decide, show (1 : Trit) + 1 = 2 by decide, zero_add, sub_self] <;>
    norm_num [grid, input, zero, noisy, strange, cosine, sine, Matrix.one_apply,
      show (2 : Trit) ≠ 0 by decide,
      show (2 : Trit) ≠ 1 by decide, show (1 : Trit) ≠ 2 by decide,
      show (0 : Trit) ≠ 2 by decide, div_eq_mul_inv] <;> ring

theorem positiveTotal {plane} (inside : Inside plane) (nonzero : plane ≠ 0) :
    0 < ∑ key, flat plane key := by
  by_contra! upper
  have nonneg (key : Point) : 0 ≤ flat plane key := by linarith [hullBound inside key]
  have vanish : flat plane = 0 := by
    funext key
    have bound := Finset.single_le_sum (s := Finset.univ) (f := flat plane)
      (fun idx _ => nonneg idx) (Finset.mem_univ key)
    exact le_antisymm (bound.trans upper) (nonneg key)
  apply nonzero
  rw [← reshape plane, vanish]; rfl

def score (plane : Plane) (key : Point) :=
  (1 - 3 * (flat plane key / ∑ idx, flat plane idx)) / 2

theorem scoreBound {plane} (inside : Inside plane) (nonzero : plane ≠ 0) (key : Point) :
    score plane key ≤ 3 / 4 := by
  have posTotal := positiveTotal inside nonzero
  have lower : -(1 / 6 : ℝ) ≤ flat plane key / ∑ idx, flat plane idx :=
    (le_div_iff₀ posTotal).mpr (by linarith [hullBound inside key])
  unfold score; linarith

theorem matrixCap {rho} (inside : Inside (wigner rho)) (unit : normalized rho) : fidelity rho ≤ 3 / 4 := by
  have bound := hullBound inside 0
  rw [wignerSum rho unit] at bound
  change -(1 : ℝ) ≤ 6 * wigner rho 0 0 at bound
  rw [origin_eq] at bound
  rw [reflection rho unit]; linarith

end P100.Exact
