module
public import P100.AllGraphs
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev Label := Word 4
abbrev Labels := Label → Label
abbrev Site := Fin 4

def Isotropic (rows cols : Labels) := ∀ one two,
  (∑ site, rows one site * cols two site) = ∑ site, rows two site * cols one site
def Distinct (rows cols : Labels) := ∀ one two, rows one = rows two → cols one = cols two → one = two

def turnQ (rows cols : Labels) (site : Site) : Labels := fun arg key =>
  if key = site then cols arg key else rows arg key
def turnP (rows cols : Labels) (site : Site) : Labels := fun arg key =>
  if key = site then -rows arg key else cols arg key

theorem turnIso {rows cols} (iso : Isotropic rows cols) (site : Site) :
    Isotropic (turnQ rows cols site) (turnP rows cols site) := by
  intro one two
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have orig := sub_eq_zero.mpr (iso one two)
  rw [← Finset.sum_sub_distrib] at orig
  refine Eq.trans ?_ orig
  apply Finset.sum_congr rfl
  intro key _
  unfold turnQ turnP
  split <;> ring

theorem turnDistinct {rows cols} (dist : Distinct rows cols) (site : Site) :
    Distinct (turnQ rows cols site) (turnP rows cols site) := by
  intro one two sameQ sameP
  apply dist <;> funext key <;> have first := congrFun sameQ key <;> have second := congrFun sameP key <;>
    by_cases eq : key = site <;> simp [turnQ, turnP, eq] at first second ⊢ <;> assumption

def collisions (rows : Labels) := Finset.univ.filter (fun pair : Label × Label => rows pair.1 = rows pair.2)

theorem reduceRank {rows cols} (iso : Isotropic rows cols) (dist : Distinct rows cols)
    (bad : ¬Function.Injective rows) : ∃ site,
    (collisions (turnQ rows cols site)).card < (collisions rows).card := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨one,two,same,diff⟩ := bad
  have neq : cols one ≠ cols two := fun eq => diff (dist one two same eq)
  obtain ⟨site, changed⟩ := Function.ne_iff.mp neq
  have orth (arg : Label) : (∑ key, rows arg key * (cols one key - cols two key)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, iso arg one, iso arg two, same, sub_self]
  refine ⟨site, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · rintro ⟨first,second⟩ mem
    simp only [collisions, Finset.mem_filter, Finset.mem_univ, true_and] at mem ⊢
    have other (key) (off : key ≠ site) : rows first key = rows second key := by
      simpa [turnQ, off] using congrFun mem key
    funext key
    by_cases eq : key = site
    · subst key
      have vanish : (∑ idx, (rows first idx - rows second idx) * (cols one idx - cols two idx)) = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, orth, sub_self]
      rw [Finset.sum_eq_single site (fun idx _ off => by rw [other idx off, sub_self, zero_mul])
        (by simp)] at vanish
      have cancel : ∀ first second : Trit, first * second = 0 → second ≠ 0 → first = 0 := by decide +kernel
      exact sub_eq_zero.mp (cancel _ _ vanish (sub_ne_zero.mpr changed))
    exact other key eq
  · intro subset
    have mem : (one,two) ∈ collisions rows := by simp [collisions, same]
    have after := subset (x := (one,two)) mem
    simp only [collisions, Finset.mem_filter, Finset.mem_univ, true_and] at after
    exact changed (by simpa [turnQ] using congrFun after site)

def Runs (rows cols : Labels) := ∀ (left right last : Plane), Inside left → Inside right → Inside last →
  ∃ result, Inside result ∧ ∀ probe : Plane,
    (∑ arg, left (rows arg 0) (cols arg 0) * right (rows arg 1) (cols arg 1) *
      last (rows arg 2) (cols arg 2) * probe (rows arg 3) (cols arg 3)) = pairing result probe

def rotated (site key : Site) (plane : Plane) : Plane :=
  if key = site then fun row col => plane (-col) row else plane

theorem turnRuns {rows cols site} (after : Runs (turnQ rows cols site) (turnP rows cols site)) : Runs rows cols := by
  intro left right last lhs rhs final
  have kept {plane} (inside : Inside plane) (key : Site) : Inside (rotated site key plane) := by
    unfold rotated; split
    · exact reflect (transpose inside)
    exact inside
  obtain ⟨result, inside, eq⟩ := after _ _ _ (kept lhs 0) (kept rhs 1) (kept final 2)
  have restore (plane : Plane) (key : Site) (arg : Label) :
      rotated site key plane (turnQ rows cols site arg key) (turnP rows cols site arg key) =
      plane (rows arg key) (cols arg key) := by
    unfold rotated turnQ turnP; split <;> simp
  have eval (probe : Plane) := eq (rotated site 3 probe)
  simp only [restore] at eval
  by_cases atOut : (3 : Site) = site
  · refine ⟨_, transpose (reflect inside), fun probe => ?_⟩
    rw [eval]
    simp only [rotated, atOut, ↓reduceIte]
    exact pairChange result probe (fun arg => (-arg.2,arg.1)) (fun arg => (arg.2,-arg.1))
      (by rintro ⟨row,col⟩; simp)
  exact ⟨result, inside, by simpa [rotated, atOut] using eval⟩

end P100.Exact
