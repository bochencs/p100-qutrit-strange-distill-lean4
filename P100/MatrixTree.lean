module
public import P100.Pauli
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0
variable {arity : ℕ}

def Stabilizer.tensor (group : Stabilizer (arity + 1)) : Choi arity where
  rows arg pos := (group.generators arg pos).1
  cols arg pos := (group.generators arg pos).2
  shift pos := (group.center pos).1
  offset pos := (group.center pos).2
  commute := by
    intro first second
    have eq := (group.maximal _).mpr ⟨first,rfl⟩ second
    simp only [form, alternating, Finset.sum_sub_distrib, sub_eq_zero] at eq
    simpa only [mul_comm] using eq
  distinct := by
    intro first second rows cols
    apply group.independent
    funext pos
    exact Prod.ext (congrFun rows pos) (congrFun cols pos)

def appendSite (arg : Word arity) (out : Trit) : Word (arity + 1) := Fin.snoc arg out

def StabilizerKraus (op : Kraus arity) : Prop :=
  ∃ (group : Stabilizer (arity + 1)) (gain : ℝ), 0 ≤ gain ∧ ∀ row col ket bra,
    op row ket * Star.star (op col bra) = (gain : ℂ) *
      group.projector (appendSite ket row) (appendSite bra col)

theorem projectorSpec {op : Kraus arity} (stabilizer : StabilizerKraus op) :
    ∃ tensor gain, StabilizerProjector op tensor gain := by
  obtain ⟨group,gain,nonneg,eq⟩ := stabilizer
  refine ⟨group.tensor, gain, nonneg, ?_⟩
  intro row col ket bra
  rw [eq, stabilizerExpansion]
  apply congrArg ((gain : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro label _
  unfold atomProduct
  rw [Fin.prod_univ_castSucc]
  simp only [appendSite, Fin.snoc_castSucc, Fin.snoc_last, Choi.factorAt, Stabilizer.tensor,
    Stabilizer.support, Pi.add_apply, Prod.fst_add, Prod.snd_add]

theorem hermitianSource (noise : ℝ) : Hermitian (noisy noise) := by
  intro top bot
  simp [noisy, strange, Matrix.one_apply, eq_comm, or_comm, apply_ite (starRingEnd ℂ), map_ofNat]

theorem hermitianOutput (op : Kraus arity) (states : Fin arity → State)
    (herm : ∀ idx, Hermitian (states idx)) : Hermitian (rawOutput op states) := by
  intro top bot
  simp only [rawOutput, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    map_sum, map_mul, map_prod, Complex.star_def, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ket _
  apply Finset.sum_congr rfl; intro bra _
  have eq (idx) : starRingEnd ℂ (states idx (bra idx) (ket idx)) = states idx (ket idx) (bra idx) :=
    (herm idx _ _).symm
  simp only [eq]
  ring

def zeroState : State := fun top bot => if top = 0 ∧ bot = 0 then 1 else 0

theorem zeroStateGrid : wigner zeroState = (1 / 3 : ℝ) • line := by
  funext row col
  have facts : ∀ key : Trit, ¬(key - 1 = 0 ∧ key + 1 = 0) ∧ ¬(key + 1 = 0 ∧ key - 1 = 0) := by decide +kernel
  simp only [wigner, zeroState, (facts row).1, (facts row).2, ↓reduceIte, and_self, line,
    Pi.smul_apply, smul_eq_mul]
  split <;> simp

inductive MatrixTree : State → Prop
  | source (noise : ℝ) : noise ∈ Set.Icc (3 / 8 : ℝ) 1 → MatrixTree (noisy noise)
  | free : MatrixTree zeroState
  | node {size : ℕ} (op : Kraus size) (small : size ≤ 3) (spec : StabilizerKraus op)
      (states : Fin size → State) : (∀ idx, MatrixTree (states idx)) → MatrixTree (rawOutput op states)
  | accept {size : ℕ} (states : Fin size → State) (weights : Fin size → ℝ) :
      (∀ idx, 0 ≤ weights idx) → (∀ idx, MatrixTree (states idx)) →
      MatrixTree (∑ idx, (weights idx : ℂ) • states idx)

theorem MatrixTree.transfer {rho} (tree : MatrixTree rho) : Hermitian rho ∧ Tree (wigner rho) := by
  induction tree with
  | source noise range => exact ⟨hermitianSource noise, .source _ range⟩
  | free =>
    rw [zeroStateGrid]
    exact ⟨by intro top bot; simp [zeroState, and_comm, apply_ite (starRingEnd ℂ)],
      .weight _ (by norm_num) .ancilla⟩
  | node op small spec states _ ih =>
    obtain ⟨tensor, gain, proj⟩ := projectorSpec spec
    exact ⟨hermitianOutput op states (fun idx => (ih idx).1),
      krausTree proj small states (fun idx => (ih idx).1) (fun idx => (ih idx).2)⟩
  | accept states weights nonneg _ ih =>
    constructor
    · intro top bot
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal]
      exact Finset.sum_congr rfl (fun idx _ => congrArg ((weights idx : ℂ) * ·) ((ih idx).1 top bot))
    rw [wignerLinear]
    exact finiteMixture _ _ (fun idx => (ih idx).2) nonneg

theorem MatrixTree.rescale {rho} (tree : MatrixTree rho) (weight : ℝ) (nonneg : 0 ≤ weight) :
    MatrixTree ((weight : ℂ) • rho) := by
  simpa using MatrixTree.accept (fun _ : Fin 1 => rho) (fun _ => weight) (fun _ => nonneg) (fun _ => tree)

#print axioms stabilizerExpansion
#print axioms projectorSpec
#print axioms MatrixTree.transfer
end P100.Exact
