module
public import P100.Arity
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def phasePoint (row col : Trit) : State := fun top bot =>
  (if top = row ∧ bot = row then 1 else 0) +
  (if top = row - 1 ∧ bot = row + 1 then (⟨cosine col, sine col⟩ : ℂ) else 0) +
  (if top = row + 1 ∧ bot = row - 1 then (⟨cosine col, -sine col⟩ : ℂ) else 0)

theorem frequencies (col freq : Trit) :
    (1 + cosine freq * (cosine col + cosine col) + sine freq * (sine col - -sine col)) / 3 =
      if col = freq then 1 else 0 := by
  have trits : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = 2 := by decide +kernel
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases trits col with rfl | rfl | rfl <;> rcases trits freq with rfl | rfl | rfl <;>
    norm_num [cosine, sine, show (2 : Trit) ≠ 0 by decide, show (2 : Trit) ≠ 1 by decide,
      show (1 : Trit) ≠ 2 by decide, show (0 : Trit) ≠ 2 by decide] <;> linarith

theorem atom (row col : Trit) : wigner (phasePoint row col) = probeAt row col := by
  funext top bot
  have facts : ∀ val ref : Trit,
      ¬(val = ref - 1 ∧ val = ref + 1) ∧ ¬(val = ref + 1 ∧ val = ref - 1) ∧
      ¬(val - 1 = ref ∧ val + 1 = ref) ∧ ¬(val + 1 = ref ∧ val - 1 = ref) ∧
      ¬(val - 1 = ref + 1 ∧ val + 1 = ref - 1) ∧ ¬(val + 1 = ref - 1 ∧ val - 1 = ref + 1) := by
    decide +kernel
  obtain ⟨one,two,three,four,five,six⟩ := facts top row
  simp only [wigner, phasePoint, one, two, three, four, five, six, and_self, ↓reduceIte,
    add_left_inj, sub_left_inj, zero_add, add_zero, probeAt]
  by_cases same : top = row
  · subst top; simpa [eq_comm] using frequencies col bot
  simp [same]

theorem flipFrequency (freq : Trit) : cosine (-freq) = cosine freq ∧ sine (-freq) = -sine freq := by
  have trits : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = 2 := by decide +kernel
  rcases trits freq with rfl | rfl | rfl <;>
    simp [cosine, sine, show -(1 : Trit) ≠ 1 by decide, show -(2 : Trit) = 1 by decide,
      show (2 : Trit) ≠ 0 by decide, show (2 : Trit) ≠ 1 by decide] <;> ring

def Hermitian (rho : State) := ∀ top bot, rho bot top = starRingEnd ℂ (rho top bot)

theorem atomPair {rho} (herm : Hermitian rho) (row col : Trit) :
    (∑ top, ∑ bot, rho top bot * phasePoint row col top bot) = (↑(3 * wigner rho row (-col)) : ℂ) := by
  have diag : (rho row row).im = 0 := by
    have eq := congrArg Complex.im (herm row row)
    simp only [Complex.conj_im] at eq
    linarith
  simp only [phasePoint, ite_and, mul_add, Finset.sum_add_distrib]
  simp [mul_ite, wigner, (flipFrequency col).1, (flipFrequency col).2]
  rw [herm (row - 1) (row + 1)]
  apply Complex.ext <;> simp [diag] <;> ring

theorem wignerLinear {index : Type} [Fintype index] (weight : index → ℝ) (states : index → State) :
    wigner (∑ idx, (weight idx : ℂ) • states idx) = ∑ idx, weight idx • wigner (states idx) := by
  funext row col
  simp only [wigner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Finset.sum_apply, Pi.smul_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro idx _; ring

end P100.Exact
