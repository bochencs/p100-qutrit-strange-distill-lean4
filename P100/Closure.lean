module
public import P100.Routes
public import P100.LineSound
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def Checked := ∀ key : Fin 12, key ≠ 0 → ∀ pair ∈ options key, ∃ cert,
    checkThirds (root key) pair.1 (suffix pair.2) cert = true

theorem coverage (key : Fin 12) (nz : key ≠ 0) : ∀ idx : Id, key ≤ family idx →
    walk stepL (route key idx) (root key) = root key ∧
    (walk stepR (route key idx) idx, family idx) ∈ options key := by
  fin_cases key
  · exact (nz rfl).elim
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
  · exact cover9
  · exact cover10
  · exact cover11

theorem rightStable (path : List Gen) (idx : Id) : family (walk stepR path idx) = family idx := by
  induction path generalizing idx with
  | nil => rfl
  | cons gen rest ih =>
    change family (walk stepR rest (stepR gen idx)) = _
    rw [ih]; unfold stepR; split <;> first | rfl | exact stable _ _

theorem lastStable (path : List Gen) (idx : Id) : family (walk stepT path idx) = family idx := by
  induction path generalizing idx with
  | nil => rfl
  | cons gen rest ih =>
    change family (walk stepT rest (stepT gen idx)) = _
    rw [ih]; exact stable _ _

theorem negStable (idx : Id) : family (opposite idx) = family idx := by
  simp only [opposite, stable]

theorem rooted (checked : Checked) (key : Fin 12) (rhs last : Id)
    (small : key ≤ family rhs) (sorted : family rhs ≤ family last) : Good (root key) rhs last := by
  by_cases nz : key = 0
  · subst key
    exact lineTriple _ _ (.base rhs) (.base last)
  obtain ⟨fixed, mem⟩ := coverage key nz rhs small
  obtain ⟨cert, pass⟩ := checked key nz _ mem
  apply rewind (route key rhs)
  rw [fixed]
  apply thirdSound pass
  apply included
  · exact fun eq => nz (le_antisymm (eq ▸ small : key ≤ 0) (Fin.zero_le _))
  rw [lastStable]
  exact sorted

theorem ordered (checked : Checked) (lhs rhs last : Id)
    (small : family lhs ≤ family rhs) (sorted : family rhs ≤ family last) : Good lhs rhs last := by
  apply rewind (normalizePath lhs)
  rw [normalizeFirst]
  apply rooted checked
  · rwa [rightStable]
  rwa [rightStable, lastStable]

theorem allTriples (checked : Checked) (lhs rhs last : Id) : Good lhs rhs last := by
  by_cases one : family lhs ≤ family rhs
  · by_cases two : family rhs ≤ family last
    · exact ordered checked _ _ _ one two
    apply swapRight
    by_cases three : family lhs ≤ family last
    · exact ordered checked _ _ _ (by rwa [negStable]) (le_of_not_ge two)
    apply swapLeft
    apply ordered checked <;> simp only [negStable] <;> omega
  apply swapLeft
  by_cases two : family lhs ≤ family last
  · exact ordered checked _ _ _ (le_of_not_ge one) two
  apply swapRight
  by_cases three : family rhs ≤ family last
  · exact ordered checked _ _ _ (by rwa [negStable]) (le_of_not_ge two)
  apply swapLeft
  apply ordered checked <;> simp only [negStable] <;> omega

theorem closed (checked : Checked) {left right last} (first : Hull left) (second : Hull right)
    (final : Hull last) : Hull (triple left right last) := by
  apply extend (operation := fun arg => triple arg right last) _ _ _ first
  · intros; funext pos; simp [triple, add_mul, Finset.sum_add_distrib]
  · intros; funext pos; simp [triple, Finset.mul_sum, mul_assoc]
  intro lhs
  apply extend (operation := fun arg => triple (vec lhs) arg last) _ _ _ second
  · intros; funext pos; simp [triple, mul_add, add_mul, Finset.sum_add_distrib]
  · intros; funext pos; simp [triple, Finset.mul_sum, mul_left_comm, mul_assoc]
  intro rhs
  apply extend (operation := fun arg => triple (vec lhs) (vec rhs) arg) _ _
    (allTriples checked lhs rhs) final
  · intros; funext pos; simp [triple, mul_add, Finset.sum_add_distrib]
  · intros; funext pos; simp [triple, Finset.mul_sum, mul_left_comm]

end P100.Exact
