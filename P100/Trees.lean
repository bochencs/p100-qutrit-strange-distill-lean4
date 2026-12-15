module
public import P100.Wigner
@[expose] public noncomputable section
open Filter Topology
namespace P100.Exact

inductive Tree : Plane → Prop
  | source (noise : ℝ) (range : noise ∈ Set.Icc (3 / 8 : ℝ) 1) : Tree (wigner (noisy noise))
  | ancilla : Tree line
  | translate {plane} (shift offset : Trit) : Tree plane → Tree (fun row col => plane (row + shift) (col + offset))
  | fourier {plane} : Tree plane → Tree (fun row col => plane (-col) row)
  | phase {plane} (coef : Trit) : Tree plane → Tree (lower coef plane)
  | binary {left right} : Tree left → Tree right → Tree (conv left right)
  | branch {left right last} (operation : Branch) : Tree left → Tree right → Tree last →
      Tree (operation.apply left right last)
  | accept {left right} : Tree left → Tree right → Tree (left + right)
  | weight {plane} (factor : ℝ) (nonneg : 0 ≤ factor) : Tree plane → Tree (factor • plane)

theorem invariant (cert : Checked) {plane} (tree : Tree plane) : Inside plane := by
  induction tree with
  | source noise range => rw [noisyGrid]; unfold Inside; rw [flatten]; exact inputHull range
  | ancilla => exact lineInside
  | translate shift offset _ ih => exact translated ih shift offset
  | fourier _ ih => exact reflect (transpose ih)
  | phase coef _ ih => exact lowerInside ih coef
  | binary _ _ lhs rhs => exact convolution lhs rhs
  | branch operation _ _ _ lhs rhs final => exact branchInside cert operation lhs rhs final
  | accept _ _ lhs rhs => exact Hull.add lhs rhs
  | weight factor nonneg _ ih => exact Hull.scale factor nonneg ih

theorem postselect (cert : Checked) {plane} (tree : Tree plane) (nonzero : plane ≠ 0) :
    Tree ((∑ key, flat plane key)⁻¹ • plane) :=
  .weight _ (inv_nonneg.mpr (positiveTotal (invariant cert tree) nonzero).le) tree

theorem finiteMixture {size : ℕ} (planes : Fin size → Plane) (weights : Fin size → ℝ)
    (branches : ∀ idx, Tree (planes idx)) (nonneg : ∀ idx, 0 ≤ weights idx) :
    Tree (∑ idx, weights idx • planes idx) := by
  suffices ∀ terms : Finset (Fin size), Tree (∑ idx ∈ terms, weights idx • planes idx) from this _
  intro terms
  induction terms using Finset.induction_on with
  | empty => simpa using Tree.weight 0 le_rfl Tree.ancilla
  | @insert idx rest fresh ih =>
    rw [Finset.sum_insert fresh]
    exact .accept (.weight _ (nonneg idx) (branches idx)) ih

theorem sharp : Tree (wigner (noisy (3 / 8))) ∧ fidelity (noisy (3 / 8)) = 3 / 4 := by
  exact ⟨.source _ ⟨le_rfl, by norm_num⟩, by rw [noisy_fidelity]; norm_num⟩

end P100.Exact
