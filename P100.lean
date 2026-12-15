module
public import P100.Trees
public import P100.Certificate
public import P100.Payload
@[expose] public noncomputable section
open Filter Topology
namespace P100.Exact

theorem stabilizerClosure (branch : Branch) {left right last}
    (lhs : Inside left) (rhs : Inside right) (final : Inside last) :
    Inside (branch.apply left right last) := branchInside checked branch lhs rhs final

theorem treeClosure {plane} (tree : Tree plane) : Inside plane := invariant checked tree

theorem obstruction {plane} (tree : Tree plane) (nonzero : plane ≠ 0) :
    (0 < ∑ key, flat plane key) ∧ Tree ((∑ key, flat plane key)⁻¹ • plane) ∧
    ∀ key, score plane key ≤ 3 / 4 :=
  ⟨positiveTotal (treeClosure tree) nonzero, postselect checked tree nonzero,
    scoreBound (treeClosure tree) nonzero⟩

theorem fidelityCeiling {rho : State} (tree : Tree (wigner rho)) (unit : normalized rho) :
    fidelity rho ≤ 3 / 4 := matrixCap (treeClosure tree) unit

theorem noDistillation (states : ℕ → State) (accepted : ∀ depth, Tree (wigner (states depth)))
    (unit : ∀ depth, normalized (states depth)) :
    ¬Tendsto (fun depth => fidelity (states depth)) atTop (𝓝 1) := by
  intro limit
  obtain ⟨depth, high⟩ := (limit.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1))).exists
  exact high.not_ge (fidelityCeiling (accepted depth) (unit depth))

theorem necessaryWidth (target : Frontier100) :
    ∃ size : ℕ, size + 1 ≤ 30 ∧ ∃ code : Code size, code.distills (2 / 5) ∧
    ∃ depth : ℕ, 0 < depth ∧ ¬(normalized (code.step^[depth] (noisy (2 / 5))) ∧
      Tree (wigner (code.step^[depth] (noisy (2 / 5))))) := by
  obtain ⟨size, small, code, works⟩ := target
  have distills := works (2 / 5) ⟨by norm_num, le_rfl⟩
  obtain ⟨depth, positive, high⟩ := escape code distills
  exact ⟨size, small, code, distills, depth, positive, fun both => high.not_ge (fidelityCeiling both.2 both.1)⟩

#print axioms stabilizerClosure
#print axioms treeClosure
#print axioms obstruction
#print axioms fidelityCeiling
#print axioms noDistillation
#print axioms sharp
#print axioms necessaryWidth

end P100.Exact
