module
public import P100.Trees
import Mathlib.Tactic.IntervalCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

structure Choi (arity : ℕ) where
  rows : Word (arity + 1) → Word (arity + 1)
  cols : Word (arity + 1) → Word (arity + 1)
  shift : Word (arity + 1)
  offset : Word (arity + 1)
  commute : ∀ one two, (∑ key, rows one key * cols two key) = ∑ key, rows two key * cols one key
  distinct : ∀ one two, rows one = rows two → cols one = cols two → one = two

variable {arity : ℕ}

def Choi.evaluate (tensor : Choi arity) (args : Fin arity → Plane) : Plane := fun row col =>
  ∑ label, let top := tensor.rows label + tensor.shift
           let bot := tensor.cols label + tensor.offset
           (∏ key : Fin arity, args key (top key.castSucc) (-bot key.castSucc)) *
             probeAt row col (top (Fin.last arity)) (bot (Fin.last arity))

def Choi.pad (tensor : Choi arity) : Choi (arity + 1) where
  rows label := Fin.cons (label 0) (tensor.rows (Fin.tail label))
  cols label := Fin.cons 0 (tensor.cols (Fin.tail label))
  shift := Fin.cons 0 tensor.shift
  offset := Fin.cons 0 tensor.offset
  commute := by
    intro one two
    conv => lhs; rw [Fin.sum_univ_succ]
    conv => rhs; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    exact tensor.commute _ _
  distinct := by
    intro one two first second
    have eq : Fin.tail one = Fin.tail two := by
      apply tensor.distinct
      · simpa using congrArg Fin.tail first
      simpa using congrArg Fin.tail second
    funext key
    cases key using Fin.cases with
    | zero => simpa using congrFun first 0
    | succ idx => exact congrFun eq idx

theorem padEvaluation (tensor : Choi arity) (args : Fin arity → Plane) :
    tensor.pad.evaluate (Fin.cons line args) = tensor.evaluate args := by
  funext row col
  unfold Choi.evaluate
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (arity + 2) => Trit)), Fintype.sum_prod_type]
  have split (val : Trit) (tail : Word (arity+1)) :
      Fin.consEquiv (fun _ : Fin (arity + 2) => Trit) (val,tail) = Fin.cons val tail := rfl
  simp only [split, Choi.pad, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
    Fin.tail_cons, Fin.castSucc_zero, Fin.castSucc_succ, show Fin.last (arity + 1) = (Fin.last arity).succ by rfl, add_zero, line]
  simp [ite_mul]

theorem threePorts (tensor : Choi 3) (args : Fin 3 → Plane) (inputs : ∀ key, Tree (args key)) :
    Tree (tensor.evaluate args) := by
  let branch : Branch := ⟨tensor.rows, tensor.cols, tensor.commute, tensor.distinct, tensor.shift, tensor.offset⟩
  convert Tree.branch branch (inputs 0) (inputs 1) (inputs 2) using 1
  funext row col
  simp only [Choi.evaluate, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Branch.apply, branch, ← mul_assoc]
  rfl

theorem paddedInputs (args : Fin arity → Plane) (inputs : ∀ key, Tree (args key)) :
    ∀ key : Fin (arity + 1), Tree ((Fin.cons line args : Fin (arity+1) → Plane) key) := by
  intro key
  cases key using Fin.cases with
  | zero => exact Tree.ancilla
  | succ idx => simpa using inputs idx

theorem allArities (tensor : Choi arity) (small : arity ≤ 3) (args : Fin arity → Plane)
    (inputs : ∀ key, Tree (args key)) : Tree (tensor.evaluate args) := by
  interval_cases arity
  · rw [← padEvaluation, ← padEvaluation, ← padEvaluation]
    exact threePorts _ _ (paddedInputs _ (paddedInputs _ (paddedInputs _ inputs)))
  · rw [← padEvaluation, ← padEvaluation]
    exact threePorts _ _ (paddedInputs _ (paddedInputs _ inputs))
  · rw [← padEvaluation]
    exact threePorts _ _ (paddedInputs _ inputs)
  exact threePorts _ _ inputs

#print axioms allArities
end P100.Exact
