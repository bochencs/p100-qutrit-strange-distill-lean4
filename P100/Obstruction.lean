module
public import P100.Result
public import P100.Conditioning
@[expose] public noncomputable section
open Filter Topology
namespace P100.Exact

theorem matrixInvariant {rho} (tree : MatrixTree rho) : Inside (wigner rho) :=
  treeClosure tree.transfer.2

theorem postselectedCeiling {rho} (tree : MatrixTree rho) (nonzero : rho ≠ 0) :
    0 < traceMass rho ∧ normalized (condition rho) ∧ MatrixTree (condition rho) ∧
    fidelity (condition rho) ≤ 3 / 4 := by
  have positive : 0 < traceMass rho := by
    rw [← totalMass]
    exact positiveTotal (matrixInvariant tree) (fun vanish => nonzero (faithful tree.transfer.1 vanish))
  have unit := normalizedCondition positive
  have accepted := treeCondition tree positive
  exact ⟨positive, unit, accepted, fidelityCeiling accepted.transfer.2 unit⟩

theorem sharpObstruction :
    (∀ rho, MatrixTree rho → rho ≠ 0 → fidelity (condition rho) ≤ 3 / 4) ∧
    ∃ rho, MatrixTree rho ∧ rho ≠ 0 ∧ fidelity (condition rho) = 3 / 4 := by
  refine ⟨fun _ tree nonzero => (postselectedCeiling tree nonzero).2.2.2,
    noisy (3 / 8), .source _ ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · intro eq
    have unit : traceMass (noisy (3 / 8)) = 1 := sharpCeiling.2.2.1
    rw [eq] at unit
    norm_num [traceMass] at unit
  · have unit : traceMass (noisy (3 / 8)) = 1 := sharpCeiling.2.2.1
    simpa [condition, unit] using sharp.2

theorem impossibleLimit (states : ℕ → State) (accepted : ∀ idx, MatrixTree (states idx))
    (nonzero : ∀ idx, states idx ≠ 0) :
    ¬Tendsto (fun idx => fidelity (condition (states idx))) atTop (𝓝 1) := by
  intro limit
  obtain ⟨idx, high⟩ := (limit.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1))).exists
  exact high.not_ge (sharpObstruction.1 _ (accepted idx) (nonzero idx))

#print axioms matrixInvariant
#print axioms postselectedCeiling
#print axioms sharpObstruction
#print axioms impossibleLimit
end P100.Exact
