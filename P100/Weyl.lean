module
public import P100.Kraus
public import Mathlib.Algebra.Field.ZMod
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def chi (val : Trit) : ℂ := ⟨cosine val, sine val⟩
theorem chiZero : chi 0 = 1 := by apply Complex.ext <;> simp [chi, cosine, sine]
theorem chiFaithful (val : Trit) : chi val = 1 ↔ val = 0 := by
  constructor
  · intro eq
    by_contra diff
    have realPart := congrArg Complex.re eq
    norm_num [chi, cosine, diff] at realPart
  rintro rfl; exact chiZero

theorem chiAdd (first second : Trit) : chi (first + second) = chi first * chi second := by
  have trits : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = 2 := by decide +kernel
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases trits first with rfl | rfl | rfl <;> rcases trits second with rfl | rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 : Trit) + 1 = 2 by decide, show (1 : Trit) + 2 = 0 by decide,
      show (2 : Trit) + 1 = 0 by decide, show (2 : Trit) + 2 = 1 by decide] <;>
    apply Complex.ext <;> norm_num [chi, cosine, sine, show (2 : Trit) ≠ 0 by decide,
      show (2 : Trit) ≠ 1 by decide] <;> linarith

theorem characterSum {space : Type} [AddCommGroup space] [Fintype space] (fn : space → Trit)
    (add : ∀ first second, fn (first + second) = fn first + fn second)
    (nontrivial : ¬∀ arg, fn arg = 0) : (∑ arg, chi (fn arg)) = 0 := by
  obtain ⟨key, neq⟩ := not_forall.mp nontrivial
  have eq := Equiv.sum_comp (Equiv.addLeft key) (fun arg => chi (fn arg))
  simp only [Equiv.coe_addLeft, add, chiAdd, ← Finset.mul_sum] at eq
  exact (mul_eq_zero.mp (show (chi (fn key) - 1) * (∑ arg, chi (fn arg)) = 0 by
    rw [sub_mul, eq, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr (mt (chiFaithful _).mp neq))

theorem pointFormula (row col top bot : Trit) : phasePoint row col top bot =
    if row = -(top + bot) then chi (col * (top - bot)) else 0 := by
  have cases3 : ∀ first second center : Trit,
      (first = center ∧ second = center ↔ center = -(first+second) ∧ first-second = 0) ∧
      (first = center-1 ∧ second = center+1 ↔ center = -(first+second) ∧ first-second = 1) ∧
      (first = center+1 ∧ second = center-1 ↔ center = -(first+second) ∧ first-second = -1) := by decide +kernel
  obtain ⟨diag,forward,reverse⟩ := cases3 top bot row
  unfold phasePoint
  simp only [diag,forward,reverse]
  have all : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = -1 := by decide +kernel
  by_cases eq : row = -(top + bot)
  · rcases all (top - bot) with zero | one | neg
    · simp [eq, zero, chiZero]
    · simp [eq, one, show (1 : Trit) ≠ -1 by decide, chi]
    simp [eq, neg, show -(1 : Trit) ≠ 1 by decide, chi, (flipFrequency col).1, (flipFrequency col).2]
  simp only [eq, false_and, ↓reduceIte, add_zero]

abbrev Cell := Trit × Trit
def alternating (one two : Cell) : Trit := one.1 * two.2 - one.2 * two.1
def displacement (cell : Cell) : State := fun top bot =>
  if top - bot = cell.1 then chi (-(top+bot) * cell.2) else 0

theorem fourierAtom (cell : Cell) (top bot : Trit) :
    (∑ arg : Cell, chi (alternating arg cell) * phasePoint arg.1 arg.2 top bot) =
      3 * displacement cell top bot := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [pointFormula, mul_ite, alternating, ← chiAdd]
  have factor (col : Trit) : (-bot + -top) * cell.2 - col * cell.1 + col * (top - bot) =
      -(top + bot) * cell.2 + col * (top - bot - cell.1) := by ring
  simp only [factor, chiAdd, ← Finset.mul_sum]
  unfold displacement
  split
  · rename_i eq
    simp [eq, chiZero, Trit, ZMod.card, mul_comm]
  rename_i diff
  have vanish := characterSum (fun col : Trit => col * (top - bot - cell.1))
    (fun _ _ => add_mul _ _ _) (fun zero => diff (sub_eq_zero.mp (by simpa using zero 1)))
  rw [vanish, mul_zero, mul_zero]

end P100.Exact
