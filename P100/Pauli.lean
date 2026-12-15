module
public import P100.Weyl
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

abbrev Points (size : ℕ) := Fin size → Cell
variable {size : ℕ}

def form (one two : Points size) := ∑ site, alternating (one site) (two site)
def atomProduct (arg : Points size) (ket bra : Word size) :=
  ∏ site, phasePoint (arg site).1 (arg site).2 (ket site) (bra site)
def pauliProduct (arg : Points size) (ket bra : Word size) :=
  ∏ site, displacement (arg site) (ket site) (bra site)

theorem chiSum (fn : Fin size → Trit) : chi (∑ idx, fn idx) = ∏ idx, chi (fn idx) := by
  suffices ∀ terms : Finset (Fin size), chi (∑ idx ∈ terms, fn idx) = ∏ idx ∈ terms, chi (fn idx) from this _
  intro terms
  induction terms using Finset.induction_on with
  | empty => simp [chiZero]
  | @insert idx rest fresh ih => rw [Finset.sum_insert fresh, Finset.prod_insert fresh, chiAdd, ih]

theorem weylExpansion (cell : Points size) (ket bra : Word size) :
    (∑ arg, chi (form arg cell) * atomProduct arg ket bra) = 3 ^ size * pauliProduct cell ket bra := by
  have eq := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun site _ => fourierAtom (cell site) (ket site) (bra site))
  simpa only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, form, chiSum, atomProduct, pauliProduct] using eq

structure Stabilizer (size : ℕ) where
  generators : Word size →ₗ[Trit] Points size
  independent : Function.Injective generators
  maximal : ∀ point, (∀ label, form point (generators label) = 0) ↔ point ∈ Set.range generators
  center : Points size

variable (group : Stabilizer size)

def Stabilizer.support (label : Word size) := group.generators label + group.center

theorem supportInj : Function.Injective group.support := by
  intro first second eq
  exact group.independent (add_right_cancel eq)

def Stabilizer.character (point : Points size) := ∑ label, chi (form (point - group.center) (group.generators label))

theorem onSupport (arg : Word size) : group.character (group.support arg) = 3 ^ size := by
  have eq := (group.maximal _).mpr ⟨arg, rfl⟩
  have card : Fintype.card (Word size) = 3 ^ size := by simp [Word, Trit, ZMod.card]
  simp [Stabilizer.support, Stabilizer.character, eq, chiZero, card]

theorem offSupport (point : Points size) (outside : point ∉ Set.range group.support) :
    group.character point = 0 := by
  apply characterSum
  · intro first second
    simp only [map_add, form, Pi.add_apply, alternating, Prod.fst_add, Prod.snd_add,
      mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro site _; ring
  intro all
  obtain ⟨arg,eq⟩ := (group.maximal _).mp all
  exact outside ⟨arg, by unfold Stabilizer.support; rw [eq, sub_add_cancel]⟩

def Stabilizer.projector (ket bra : Word size) :=
  ∑ label, chi (-form group.center (group.generators label)) * pauliProduct (group.generators label) ket bra

theorem stabilizerExpansion (ket bra : Word size) :
    group.projector ket bra = ∑ label, atomProduct (group.support label) ket bra := by
  have count : (3 : ℂ) ^ size ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ count
  rw [Stabilizer.projector, Finset.mul_sum, Finset.mul_sum]
  trans ∑ point, group.character point * atomProduct point ket bra
  · unfold Stabilizer.character
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun point label => chi (form (point - group.center) (group.generators label)) *
      atomProduct point ket bra)]
    apply Finset.sum_congr rfl
    intro label _
    rw [mul_left_comm, ← weylExpansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro point _
    rw [← mul_assoc, ← chiAdd]
    have eq : -form group.center (group.generators label) + form point (group.generators label) =
        form (point - group.center) (group.generators label) := by
      simp only [form, alternating, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro site _; ring
    rw [eq]
  symm
  exact Fintype.sum_of_injective _ (supportInj group) _ _
    (fun point outside => by rw [offSupport group point outside, zero_mul])
    (fun arg => by rw [onSupport])

end P100.Exact
