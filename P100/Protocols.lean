module
public import P100
public import P100.Clifford
@[expose] public noncomputable section
open Filter Topology
namespace P100.Exact

theorem cliffordObstruction {plane} (protocol : Protocol plane) (nonzero : plane ≠ 0) :
    (0 < ∑ key, flat plane key) ∧ ∀ key, score plane key ≤ 3 / 4 :=
  ⟨(obstruction protocol.tree nonzero).1, (obstruction protocol.tree nonzero).2.2⟩

theorem cliffordCeiling {rho : State} (protocol : Protocol (wigner rho)) (unit : normalized rho) :
    fidelity rho ≤ 3 / 4 := fidelityCeiling protocol.tree unit

theorem cliffordNoLimit (states : ℕ → State) (accepted : ∀ depth, Protocol (wigner (states depth)))
    (unit : ∀ depth, normalized (states depth)) :
    ¬Tendsto (fun depth => fidelity (states depth)) atTop (𝓝 1) :=
  noDistillation states (fun depth => (accepted depth).tree) unit

theorem sharpProtocol : Protocol (wigner (noisy (3 / 8))) ∧ fidelity (noisy (3 / 8)) = 3 / 4 :=
  ⟨.leaf _ ⟨le_rfl, by norm_num⟩, sharp.2⟩

#print axioms projectedRank
#print axioms projectedTree
#print axioms cliffordObstruction
#print axioms cliffordCeiling
#print axioms cliffordNoLimit
#print axioms sharpProtocol

end P100.Exact
