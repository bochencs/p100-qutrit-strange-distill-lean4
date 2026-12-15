module
public import P100.MatrixTree
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def traceMass (rho : State) := (rho 0 0 + rho 1 1 + rho 2 2).re
def condition (rho : State) := ((traceMass rho)⁻¹ : ℝ) • rho

theorem totalMass (rho : State) : (∑ key, flat (wigner rho) key) = traceMass rho := by
  have rowSum (row) : (∑ col, wigner rho row col) = (rho row row).re := by
    rw [tritSum]
    simp [wigner, cosine, sine, show (2 : Trit) ≠ 0 by decide, show (2 : Trit) ≠ 1 by decide]
    ring
  have eq (row col) : flat (wigner rho) (point row col) = wigner rho row col :=
    congrFun (congrFun (reshape _) row) col
  rw [planeSum]
  simp only [eq, rowSum]
  rw [tritSum]
  simp [traceMass]

theorem faithful {rho} (herm : Hermitian rho) (vanish : wigner rho = 0) : rho = 0 := by
  have localZero (row : Trit) : rho row row = 0 ∧ rho (row-1) (row+1) = 0 ∧ rho (row+1) (row-1) = 0 := by
    have atFreq (freq : Trit) : wigner rho row freq = 0 := congrFun (congrFun vanish row) freq
    have zero := atFreq 0
    have one := atFreq 1
    have two := atFreq 2
    simp only [wigner, herm (row-1) (row+1), Complex.conj_re, Complex.conj_im] at zero one two
    norm_num [cosine, sine, show (2 : Trit) ≠ 0 by decide, show (2 : Trit) ≠ 1 by decide] at zero one two
    have diag := congrArg Complex.im (herm row row)
    rw [Complex.conj_im] at diag
    have imag : (rho (row-1) (row+1)).im = 0 := by
      apply (mul_eq_zero.mp (show Real.sqrt 3 * (rho (row-1) (row+1)).im = 0 by linarith)).resolve_left
      positivity
    have forward : rho (row-1) (row+1) = 0 := by
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
    refine ⟨?_, forward, by rw [herm (row-1) (row+1), forward, map_zero]⟩
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  have pairs : ∀ top bot : Trit, ∃ row : Trit, (top = row ∧ bot = row) ∨
      (top = row-1 ∧ bot = row+1) ∨ (top = row+1 ∧ bot = row-1) := by decide +kernel
  ext top bot : 1
  obtain ⟨row, pair⟩ := pairs top bot
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (localZero _).1
  · exact (localZero _).2.1
  · exact (localZero _).2.2

theorem normalizedCondition {rho} (positive : 0 < traceMass rho) : normalized (condition rho) := by
  unfold normalized condition
  simp [Complex.real_smul, ← mul_add]
  simpa only [traceMass, Complex.add_re] using inv_mul_cancel₀ positive.ne'

theorem treeCondition {rho} (tree : MatrixTree rho) (positive : 0 < traceMass rho) :
    MatrixTree (condition rho) := by
  convert tree.rescale _ (inv_nonneg.mpr positive.le) using 1
  ext top bot : 1
  simp [condition, Complex.real_smul]

end P100.Exact
