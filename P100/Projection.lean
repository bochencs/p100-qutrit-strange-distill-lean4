module
public import P100.Trees
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public noncomputable section
namespace P100.Exact
open Module LinearMap
set_option maxHeartbeats 0

abbrev Phase := Label × Label
def symplectic : Phase →ₗ[Trit] Module.Dual Trit Phase where
  toFun first :=
    { toFun := fun second => (∑ site, first.1 site * second.2 site) - ∑ site, second.1 site * first.2 site
      map_add' := by
        intro left right
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro factor arg
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (first.1 _) factor, mul_assoc, ← Finset.mul_sum, mul_sub] }
  map_add' := by
    intro left right
    apply LinearMap.ext; intro arg
    simp [add_mul, mul_add, Finset.sum_add_distrib]; ring
  map_smul' := by
    intro factor first
    apply LinearMap.ext; intro arg
    simp [mul_left_comm (arg.1 _) factor, mul_assoc, ← Finset.mul_sum, mul_sub]

theorem nondegenerate : Function.Injective symplectic := by
  intro left right same
  apply Prod.ext <;> funext key
  · have eq := DFunLike.congr_fun same (0, basis key)
    simpa [symplectic, basis] using eq
  have eq := DFunLike.congr_fun same (basis key, 0)
  simpa [symplectic, basis] using eq

theorem isotropicRank (space : Submodule Trit Phase)
    (iso : ∀ one ∈ space, ∀ two ∈ space, symplectic one two = 0) : finrank Trit space ≤ 4 := by
  let embed := (symplectic.comp space.subtype).codRestrict space.dualAnnihilator
    (fun arg => (Submodule.mem_dualAnnihilator _).mpr (iso _ arg.property))
  have inj : Function.Injective embed := by
    intro left right same
    exact Subtype.ext (nondegenerate (congrArg Subtype.val same))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq space
  have size : finrank Trit Phase = 8 := by simp [Phase, Label, Word, finrank_prod]
  omega

abbrev Params (count : ℕ) := Label × Word count

structure Tableau (count : ℕ) where
  external : Params count →ₗ[Trit] Phase
  syndrome : Params count →ₗ[Trit] Word count
  momentum : Params count →ₗ[Trit] Module.Dual Trit (Word count)
  distinct : ∀ one two, external one = external two → syndrome one = syndrome two →
    momentum one = momentum two → one = two
  isotropic : ∀ one two, symplectic (external one) (external two) + momentum two (syndrome one) -
    momentum one (syndrome two) = 0

variable {count : ℕ} (table : Tableau count)

def Tableau.project := table.external.comp (ker table.syndrome).subtype

theorem projectedIso : ∀ one ∈ range table.project, ∀ two ∈ range table.project, symplectic one two = 0 := by
  rintro _ ⟨one,rfl⟩ _ ⟨two,rfl⟩
  have first : table.syndrome one = 0 := one.property
  have second : table.syndrome two = 0 := two.property
  simpa [Tableau.project, first, second] using table.isotropic one two

theorem projectedRank : finrank Trit (range table.project) = 4 := by
  have upper := isotropicRank _ (projectedIso table)
  let shadows := (table.momentum.comp ((ker table.syndrome).subtype.comp (ker table.project).subtype))
  have lands (arg : ker table.project) : shadows arg ∈ (range table.syndrome).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨other, rfl⟩
    have first : table.syndrome arg.val = 0 := arg.val.property
    have second : table.external arg.val = 0 := arg.property
    simpa [shadows, first, second] using table.isotropic other arg.val
  let embed := shadows.codRestrict (range table.syndrome).dualAnnihilator lands
  have inj : Function.Injective embed := by
    intro left right same
    apply Subtype.ext; apply Subtype.ext
    apply table.distinct
    · exact left.property.trans right.property.symm
    · exact left.val.property.trans right.val.property.symm
    · exact congrArg Subtype.val same
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have total := table.syndrome.finrank_range_add_finrank_ker
  have rest := table.project.finrank_range_add_finrank_ker
  have dual := Subspace.finrank_add_finrank_dualAnnihilator_eq (range table.syndrome)
  have size : finrank Trit (Params count) = 4 + finrank Trit (Word count) := by
    simp [Params, Label, Word, finrank_prod]
  omega

end P100.Exact
