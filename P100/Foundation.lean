module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Filter Topology Matrix

namespace P100

abbrev Trit := ZMod 3
abbrev Word (size : ℕ) := Fin size → Trit
abbrev State := Matrix Trit Trit ℂ

def strange : State := fun row col =>
  if row = 0 ∨ col = 0 then 0 else if row = col then 1 / 2 else -1 / 2

def noisy (noise : ℝ) : State :=
  (1 - (noise : ℂ)) • strange + ((noise : ℂ) / 3) • (1 : State)

def fidelity (rho : State) : ℝ :=
  (rho 1 1 + rho 2 2 - rho 1 2 - rho 2 1).re / 2

def origin (rho : State) : ℝ := (rho 0 0 + rho 1 2 + rho 2 1).re / 3

def normalized (rho : State) : Prop :=
  (rho 0 0 + rho 1 1 + rho 2 2).re = 1

theorem reflection (rho : State) (unitTrace : normalized rho) :
    fidelity rho = (1 - 3 * origin rho) / 2 := by
  unfold normalized at unitTrace
  unfold fidelity origin
  simp only [Complex.add_re, Complex.sub_re] at *
  linarith

theorem noisy_fidelity (noise : ℝ) : fidelity (noisy noise) = 1 - 2 * noise / 3 := by
  have diff : (1 : Trit) ≠ 2 := by decide
  have rev : (2 : Trit) ≠ 1 := Ne.symm diff
  have nz : (2 : Trit) ≠ 0 := by decide
  norm_num [fidelity, noisy, strange, Matrix.one_apply, diff, rev, nz, div_eq_mul_inv]
  ring

variable {size : ℕ}

def pauli (shift phase : Word size) (power : Trit) : Matrix (Word size) (Word size) ℂ :=
  fun row col => if row = col + shift then
    Complex.exp (2 * Real.pi * Complex.I *
      ((power + ∑ pos, phase pos * col pos).val : ℂ) / 3) else 0

structure Code (ancillas : ℕ) where
  decoder : Matrix (Word (ancillas + 1)) (Word (ancillas + 1)) ℂ
  unitary : decoderᴴ * decoder = 1
  clifford : ∀ shift phase, ∃ newShift newPhase power,
    decoder * pauli shift phase 0 * decoderᴴ = pauli newShift newPhase power
  syndrome : Word ancillas
  twirl : Bool

def Code.branch (code : Code size) : Matrix Trit (Word (size + 1)) ℂ :=
  fun out => code.decoder (Fin.cons out code.syndrome)

def Code.raw (code : Code size) (rho : State) : State :=
  code.branch * Matrix.of (fun row col : Word (size + 1) =>
    ∏ pos, rho (row pos) (col pos)) * code.branchᴴ

def Code.step (code : Code size) (rho : State) : State :=
  let output := code.raw rho
  let accepted := (trace output)⁻¹ • output
  if code.twirl then noisy (3 * (1 - fidelity accepted) / 2) else accepted

def Code.distills (code : Code size) (noise : ℝ) : Prop :=
  let states := fun depth : ℕ => code.step^[depth] (noisy noise)
  (∀ depth, 0 < (trace (code.raw (states depth))).re) ∧
  Tendsto (fun depth => fidelity (states depth)) atTop (𝓝 1)

def Frontier100 : Prop := ∃ size : ℕ, size + 1 ≤ 30 ∧ ∃ code : Code size,
  ∀ noise ∈ Set.Icc (0 : ℝ) (2 / 5), code.distills noise

theorem escape (code : Code size) (works : code.distills (2 / 5)) :
    ∃ depth : ℕ, 0 < depth ∧ 3 / 4 < fidelity (code.step^[depth] (noisy (2 / 5))) := by
  exact ((eventually_gt_atTop (0 : ℕ)).and
    (works.2.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)))).exists

def transfer (code : Code size) (noise : ℝ) : ℝ :=
  let output := code.raw (noisy noise)
  3 * (1 - fidelity ((trace output)⁻¹ • output)) / 2

theorem raw_continuous (code : Code size) (row col : Trit) :
    Continuous (fun noise => code.raw (noisy noise) row col) := by
  simp only [Code.raw, Matrix.mul_apply, Matrix.of_apply, noisy, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem transfer_continuous (code : Code size) (noise : ℝ)
    (success : 0 < (trace (code.raw (noisy noise))).re) :
    ContinuousAt (transfer code) noise := by
  have nonzero : trace (code.raw (noisy noise)) ≠ 0 := by
    intro vanishes
    simp [vanishes] at success
  have traceCont : Continuous (fun input => trace (code.raw (noisy input))) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum _ fun pos _ => raw_continuous code pos pos
  have inverse := traceCont.continuousAt.inv₀ nonzero
  have entry (row col : Trit) := (raw_continuous code row col).continuousAt (x := noise)
  unfold transfer
  simp only [fidelity, Matrix.smul_apply, smul_eq_mul]
  have component (row col : Trit) := inverse.mul (entry row col)
  have combination := (((component 1 1).add (component 2 2)).sub (component 1 2)).sub
    (component 2 1)
  exact (continuousAt_const.mul (continuousAt_const.sub
    ((Complex.continuous_re.continuousAt.comp combination).div_const 2))).div_const 2

theorem twirled_step (code : Code size) (tw : code.twirl = true) (noise : ℝ) :
    code.step (noisy noise) = noisy (transfer code noise) := by
  simp [Code.step, tw, transfer]

theorem twirled_iterate (code : Code size) (tw : code.twirl = true) (noise : ℝ)
    (depth : ℕ) : code.step^[depth] (noisy noise) = noisy ((transfer code)^[depth] noise) := by
  induction depth with
  | zero => rfl
  | succ depth ih => rw [Function.iterate_succ_apply', ih, twirled_step code tw,
      Function.iterate_succ_apply']

theorem improvement (code : Code size) (tw : code.twirl = true) {cap : ℝ}
    (works : ∀ input ∈ Set.Icc 0 cap, code.distills input)
    (upper : transfer code cap ≤ cap) {noise : ℝ} (positive : 0 < noise)
    (below : noise ≤ cap) : transfer code noise < noise := by
  by_contra! bad
  have cont : ContinuousOn (fun input => input - transfer code input) (Set.Icc noise cap) := by
    intro input bounds
    exact (continuousAt_id.sub (transfer_continuous code input
      ((works input ⟨positive.le.trans bounds.1, bounds.2⟩).1 0))).continuousWithinAt
  obtain ⟨point, bounds, equal⟩ := intermediate_value_Icc below cont
    (show (0 : ℝ) ∈ Set.Icc (noise - transfer code noise) (cap - transfer code cap) from
      ⟨sub_nonpos.mpr bad, sub_nonneg.mpr upper⟩)
  have fixed : code.step (noisy point) = noisy point := by
    rw [twirled_step code tw, (sub_eq_zero.mp equal).symm]
  have limit := (works point ⟨positive.le.trans bounds.1, bounds.2⟩).2
  simp only [Function.iterate_fixed fixed, noisy_fidelity] at limit
  have impossible : 1 - 2 * point / 3 = 1 := tendsto_nhds_unique tendsto_const_nhds limit
  linarith [bounds.1]

theorem sufficient (code : Code size) (tw : code.twirl = true) {cap : ℝ}
    (success : ∀ input ∈ Set.Icc 0 cap, 0 < (trace (code.raw (noisy input))).re)
    (bounds : ∀ input ∈ Set.Icc 0 cap, transfer code input ∈ Set.Icc 0 input)
    (strict : ∀ input ∈ Set.Ioc 0 cap, transfer code input < input)
    (noise : ℝ) (start : noise ∈ Set.Icc 0 cap) : code.distills noise := by
  let orbit := fun depth : ℕ => (transfer code)^[depth] noise
  have step (depth : ℕ) : orbit (depth + 1) = transfer code (orbit depth) :=
    Function.iterate_succ_apply' _ _ _
  have inside (depth : ℕ) : orbit depth ∈ Set.Icc 0 cap := by
    induction depth with
    | zero => exact start
    | succ depth ih =>
      rw [step]
      exact ⟨(bounds _ ih).1, (bounds _ ih).2.trans ih.2⟩
  have anti : Antitone orbit := antitone_nat_of_succ_le fun depth => by
    rw [step]; exact (bounds _ (inside depth)).2
  let point := ⨅ depth, orbit depth
  have limit : Tendsto orbit atTop (𝓝 point) :=
    tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨depth, rfl⟩; exact (inside depth).1⟩
  have included := isClosed_Icc.mem_of_tendsto limit (Eventually.of_forall inside)
  have fixed : transfer code point = point := by
    have first := (transfer_continuous code point (success _ included)).tendsto.comp limit
    have second := limit.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique first (by simpa only [Function.comp_def, step] using second)
  have vanish : point = 0 := by
    by_contra neq
    exact (strict point ⟨lt_of_le_of_ne included.1 (Ne.symm neq), included.2⟩).ne fixed
  constructor
  · intro depth
    simp only [twirled_iterate code tw]
    exact success _ (inside depth)
  · simp only [twirled_iterate code tw, noisy_fidelity]
    have result := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul limit).div_const 3)
    simpa only [vanish, mul_zero, zero_div, sub_zero] using result

def seed : Fin 12 → Fin 9 → ℤ := ![
  ![1, 1, 1, 0, 0, 0, 0, 0, 0],
  ![-8, 7, 7, 7, 7, 7, 7, 7, 7],
  ![6, -3, -3, 14, 14, 14, 14, 14, 14],
  ![-6, 3, 3, 14, 14, 14, 14, 14, 14],
  ![54, -21, -21, 49, 49, 49, 49, 49, 49],
  ![133, 133, -242, 343, 343, 343, 343, 343, 343],
  ![122, -28, -28, 77, 77, 77, 152, 152, 152],
  ![1435, 245, 245, 1435, 245, 245, 1696, 1736, 1736],
  ![-609, 1266, -609, 2401, 2401, 2401, 2401, 2401, 2401],
  ![294, 294, -456, 539, 539, 539, 1064, 1064, 1064],
  ![5243, 343, 343, 5243, 343, 343, 7718, 7693, 7693],
  ![2588, -1162, -1162, 3773, 3773, 3773, 7448, 7448, 7448]]

set_option maxHeartbeats 2000000 in
theorem seed_bound : ∀ kind pos, -(∑ idx, seed kind idx) ≤ 6 * seed kind pos := by
  decide

abbrev Coordinates := Fin 9 → ℝ

inductive Cone : Coordinates → Prop
  | ray (kind : Fin 12) (perm : Equiv.Perm (Fin 9)) :
      Cone (fun pos => (seed kind (perm pos) : ℝ))
  | combine {left right : Coordinates} : Cone left → Cone right → Cone (left + right)
  | scale {vector : Coordinates} (weight : ℝ) : 0 ≤ weight → Cone vector → Cone (weight • vector)

theorem cone_bound {vector : Coordinates} (inside : Cone vector) (pos : Fin 9) :
    -(∑ idx, vector idx) ≤ 6 * vector pos := by
  induction inside with
  | ray kind perm =>
    rw [Equiv.sum_comp perm (fun idx => (seed kind idx : ℝ))]
    change -(∑ idx, (seed kind idx : ℝ)) ≤ 6 * (seed kind (perm pos) : ℝ)
    exact_mod_cast seed_bound kind (perm pos)
  | combine _ _ first second =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    linarith
  | scale weight nonneg _ bound =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left bound nonneg]

def Represented (rho : State) : Prop := normalized rho ∧
  ∃ vector : Coordinates, Cone vector ∧ (∑ idx, vector idx) = 1 ∧ vector 0 = origin rho

theorem fidelity_cap {rho : State} (represented : Represented rho) : fidelity rho ≤ 3 / 4 := by
  obtain ⟨unitTrace, vector, inside, total, atZero⟩ := represented
  have bound := cone_bound inside 0
  rw [total, atZero] at bound
  rw [reflection rho unitTrace]
  linarith

theorem necessary_escape (target : Frontier100) :
    ∃ size : ℕ, size + 1 ≤ 30 ∧ ∃ code : Code size,
      (∀ noise ∈ Set.Icc (0 : ℝ) (2 / 5), code.distills noise) ∧
      ∃ depth : ℕ, 0 < depth ∧ ¬Represented (code.step^[depth] (noisy (2 / 5))) := by
  obtain ⟨size, small, code, works⟩ := target
  obtain ⟨depth, positive, high⟩ := escape code (works _ ⟨by norm_num, le_rfl⟩)
  exact ⟨size, small, code, works, depth, positive, fun repr => high.not_ge (fidelity_cap repr)⟩

theorem certificate (code : Code size) (small : size + 1 ≤ 30) (tw : code.twirl = true)
    (success : ∀ input ∈ Set.Icc (0 : ℝ) (2 / 5), 0 < (trace (code.raw (noisy input))).re)
    (bounds : ∀ input ∈ Set.Icc (0 : ℝ) (2 / 5), transfer code input ∈ Set.Icc 0 input)
    (strict : ∀ input ∈ Set.Ioc (0 : ℝ) (2 / 5), transfer code input < input) : Frontier100 :=
  ⟨size, small, code, sufficient code tw success bounds strict⟩

#print axioms reflection
#print axioms noisy_fidelity
#print axioms escape
#print axioms raw_continuous
#print axioms transfer_continuous
#print axioms twirled_step
#print axioms twirled_iterate
#print axioms improvement
#print axioms sufficient
#print axioms seed_bound
#print axioms cone_bound
#print axioms fidelity_cap
#print axioms necessary_escape
#print axioms certificate

end P100
