module
public import P100.PhasePoint
@[expose] public noncomputable section
namespace P100.Exact
open Matrix
set_option maxHeartbeats 0
variable {arity : ℕ}

abbrev Kraus (arity : ℕ) := Matrix Trit (Word arity) ℂ

def rawOutput (op : Kraus arity) (states : Fin arity → State) : State :=
  op * Matrix.of (fun ket bra : Word arity => ∏ idx, states idx (ket idx) (bra idx)) * opᴴ

def Choi.factorAt (tensor : Choi arity) (label : Word (arity + 1)) (site : Fin (arity + 1)) : State :=
  phasePoint ((tensor.rows label + tensor.shift) site) ((tensor.cols label + tensor.offset) site)

def StabilizerProjector (op : Kraus arity) (tensor : Choi arity) (gain : ℝ) :=
  0 ≤ gain ∧ ∀ row col ket bra,
    op row ket * Star.star (op col bra) = (gain : ℂ) *
      ∑ label, (∏ idx : Fin arity, tensor.factorAt label idx.castSucc (ket idx) (bra idx)) *
        tensor.factorAt label (Fin.last arity) row col

def Choi.coefficient (tensor : Choi arity) (states : Fin arity → State) (label : Word (arity + 1)) :=
  ∏ idx : Fin arity, wigner (states idx) ((tensor.rows label + tensor.shift) idx.castSucc)
    (-((tensor.cols label + tensor.offset) idx.castSucc))

theorem separate (fn : Fin arity → Trit → Trit → ℂ) :
    (∑ bra : Word arity, ∑ ket : Word arity, ∏ idx, fn idx (ket idx) (bra idx)) =
    ∏ idx, ∑ top, ∑ bot, fn idx top bot := by
  rw [Finset.sum_comm]
  simp only [Fintype.prod_sum]

theorem inputPair (tensor : Choi arity) (states : Fin arity → State) (herm : ∀ idx, Hermitian (states idx))
    (label : Word (arity + 1)) :
    (∑ bra : Word arity, ∑ ket : Word arity, ∏ idx : Fin arity,
      states idx (ket idx) (bra idx) * tensor.factorAt label idx.castSucc (ket idx) (bra idx)) =
      (3 : ℂ) ^ arity * ↑(tensor.coefficient states label) := by
  rw [separate (fun idx top bot => states idx top bot * tensor.factorAt label idx.castSucc top bot)]
  simp only [Choi.factorAt, atomPair (herm _), Choi.coefficient, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem synthesis {op : Kraus arity} {tensor : Choi arity} {gain : ℝ}
    (spec : StabilizerProjector op tensor gain) (states : Fin arity → State)
    (herm : ∀ idx, Hermitian (states idx)) : rawOutput op states =
      ∑ label, (↑(gain * 3 ^ arity * tensor.coefficient states label) : ℂ) •
        tensor.factorAt label (Fin.last arity) := by
  ext row col : 1
  let term := fun (label : Word (arity + 1)) (bra ket : Word arity) =>
    (∏ idx : Fin arity, states idx (ket idx) (bra idx) * tensor.factorAt label idx.castSucc (ket idx) (bra idx)) *
      (gain : ℂ) * tensor.factorAt label (Fin.last arity) row col
  trans ∑ bra, ∑ ket, ∑ label, term label bra ket
  · simp only [rawOutput, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro bra _
    apply Finset.sum_congr rfl; intro ket _
    rw [mul_right_comm, spec.2, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro label _
    simp only [term, Finset.prod_mul_distrib]
    ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_comm (f := fun ket label => term label _ ket)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro label _
  simp only [term, ← Finset.sum_mul, inputPair tensor states herm label, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

theorem krausWigner {op : Kraus arity} {tensor : Choi arity} {gain : ℝ}
    (spec : StabilizerProjector op tensor gain) (states : Fin arity → State)
    (herm : ∀ idx, Hermitian (states idx)) :
    wigner (rawOutput op states) = (gain * 3 ^ arity) • tensor.evaluate (fun idx => wigner (states idx)) := by
  rw [synthesis spec states herm, wignerLinear]
  funext row col
  simp only [Choi.factorAt, atom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Choi.evaluate, Choi.coefficient, Finset.mul_sum, mul_assoc, probeAt, eq_comm]

theorem krausTree {op : Kraus arity} {tensor : Choi arity} {gain : ℝ}
    (spec : StabilizerProjector op tensor gain) (small : arity ≤ 3) (states : Fin arity → State)
    (herm : ∀ idx, Hermitian (states idx)) (children : ∀ idx, Tree (wigner (states idx))) :
    Tree (wigner (rawOutput op states)) := by
  rw [krausWigner spec states herm]
  exact .weight _ (mul_nonneg spec.1 (by positivity)) (allArities tensor small _ children)

#print axioms krausWigner
#print axioms krausTree
end P100.Exact
