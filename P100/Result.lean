module
public import P100.Protocols
public import P100.Arity
@[expose] public noncomputable section
open Filter Topology
namespace P100.Exact

inductive Experiment : Plane → Prop
  | source (noise : ℝ) : noise ∈ Set.Icc (3 / 8 : ℝ) 1 → Experiment (wigner (noisy noise))
  | free : Experiment line
  | vertex {arity : ℕ} (tensor : Choi arity) (small : arity ≤ 3) (args : Fin arity → Plane) :
      (∀ key, Experiment (args key)) → Experiment (tensor.evaluate args)
  | post {count : ℕ} (gate : Clifford count) (outcome : Word count) {left right last} :
      Experiment left → Experiment right → Experiment last → Experiment (gate.post outcome left right last)
  | accept {size : ℕ} (planes : Fin size → Plane) (weights : Fin size → ℝ) :
      (∀ idx, 0 ≤ weights idx) → (∀ idx, Experiment (planes idx)) →
      Experiment (∑ idx, weights idx • planes idx)
  | normalize {plane} : Experiment plane → plane ≠ 0 → Experiment ((∑ key, flat plane key)⁻¹ • plane)

theorem Experiment.tree {plane} (experiment : Experiment plane) : Tree plane := by
  induction experiment with
  | source noise range => exact .source noise range
  | free => exact .ancilla
  | vertex tensor small args _ ih => exact allArities tensor small args ih
  | post gate outcome _ _ _ lhs rhs final => exact cliffordTree gate outcome lhs rhs final
  | accept planes weights nonneg _ ih => exact finiteMixture planes weights ih nonneg
  | normalize _ nonzero ih => exact postselect checked ih nonzero

theorem invariantCone {plane} (experiment : Experiment plane) : Inside plane := treeClosure experiment.tree

theorem arbitraryDepth {plane} (experiment : Experiment plane) (nonzero : plane ≠ 0) :
    (0 < ∑ key, flat plane key) ∧ ∀ key, score plane key ≤ 3 / 4 :=
  ⟨positiveTotal (invariantCone experiment) nonzero, scoreBound (invariantCone experiment) nonzero⟩

theorem sharpCeiling : (∀ rho, Experiment (wigner rho) → normalized rho → fidelity rho ≤ 3 / 4) ∧
    Experiment (wigner (noisy (3 / 8))) ∧ normalized (noisy (3 / 8)) ∧ fidelity (noisy (3 / 8)) = 3 / 4 := by
  refine ⟨fun _ experiment unit => fidelityCeiling experiment.tree unit, .source _ ⟨le_rfl, by norm_num⟩,
    ?_, sharp.2⟩
  norm_num [normalized, noisy, strange, Matrix.one_apply, show (2 : Trit) ≠ 0 by decide, div_eq_mul_inv]

theorem noSequence (states : ℕ → State) (accepted : ∀ depth, Experiment (wigner (states depth)))
    (unit : ∀ depth, normalized (states depth)) :
    ¬Tendsto (fun depth => fidelity (states depth)) atTop (𝓝 1) :=
  noDistillation states (fun depth => (accepted depth).tree) unit

#print axioms invariantCone
#print axioms arbitraryDepth
#print axioms sharpCeiling
#print axioms noSequence
end P100.Exact
