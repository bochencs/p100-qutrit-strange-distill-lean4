module
public import P100.Isotropy
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def basis (site : Site) : Label := fun key => if key = site then 1 else 0

def pack : Quad ≃ Label where
  toFun arg := ![arg.1, arg.2.1, arg.2.2.1, arg.2.2.2]
  invFun arg := (arg 0, arg 1, arg 2, arg 3)
  left_inv _ := rfl
  right_inv arg := by funext key; fin_cases key <;> rfl

theorem fullRank (checked : Checked) {rows cols} (iso : Isotropic rows cols)
    (inj : Function.Injective rows) : Runs rows cols := by
  let perm := Equiv.ofBijective rows (Finite.injective_iff_bijective.mp inj)
  let coeff := fun site => cols (perm.symm (basis site))
  have back (arg) : rows (perm.symm arg) = arg := perm.apply_symm_apply arg
  have formula (arg : Label) (site : Site) : cols arg site = ∑ key, rows arg key * coeff site key := by
    have eq := iso (perm.symm (basis site)) arg
    rw [back] at eq
    simpa [basis, coeff] using eq
  have symm (first second : Site) : coeff first second = coeff second first := by
    have eq := formula (perm.symm (basis first)) second
    rw [back] at eq
    simpa [basis, coeff] using eq
  let graph : Graph := ⟨coeff 0 1, coeff 0 2, coeff 0 3, coeff 1 2, coeff 1 3, coeff 2 3⟩
  intro left right last lhs rhs final
  obtain ⟨output, inside, eq⟩ := allGraphs checked graph (lowerInside lhs (-coeff 0 0))
    (lowerInside rhs (-coeff 1 1)) (lowerInside final (-coeff 2 2))
  obtain ⟨result, valid, change⟩ := lowerPair inside (-coeff 3 3)
  refine ⟨result, valid, fun probe => ?_⟩
  rw [← change, ← eq, ← Equiv.sum_comp (pack.trans perm.symm)]
  simp only [sum4, Fintype.sum_prod_type, Equiv.trans_apply, back]
  apply Finset.sum_congr rfl; intro top _
  apply Finset.sum_congr rfl; intro mid _
  apply Finset.sum_congr rfl; intro bot _
  apply Finset.sum_congr rfl; intro out _
  simp only [formula, back, Fin.sum_univ_succ, graphForm, graph, lower]
  have packed : pack (top,mid,bot,out) = ![top,mid,bot,out] := rfl
  simp [packed, symm 1 0, symm 2 0, symm 3 0, symm 2 1, symm 3 1, symm 3 2]
  ring_nf

theorem stabilizer (checked : Checked) (rows cols : Labels) (iso : Isotropic rows cols)
    (dist : Distinct rows cols) : Runs rows cols := by
  by_cases inj : Function.Injective rows
  · exact fullRank checked iso inj
  obtain ⟨site, smaller⟩ := reduceRank iso dist inj
  exact turnRuns (stabilizer checked _ _ (turnIso iso site) (turnDistinct dist site))
termination_by (collisions rows).card

theorem translated {plane} (inside : Inside plane) (shift offset : Trit) :
    Inside (fun row col => plane (row + shift) (col + offset)) := by
  have once {fn} (good : Inside fn) : Inside (fun row col => fn (row + 1) col) := by
    apply insideMap good 0
    have eq : ∀ key, pos (move 0 key) = pos key + 1 ∧ mom (move 0 key) = mom key := by decide +kernel
    intro key; rw [(eq key).1, (eq key).2]
  have many {fn} (good : Inside fn) (val : Trit) : Inside (fun row col => fn (row + val) col) := by
    have all : ∀ key : Trit, key = 0 ∨ key = 1 ∨ key = 1 + 1 := by decide +kernel
    rcases all val with rfl | rfl | rfl
    · simpa using good
    · exact once good
    simpa only [add_assoc] using once (once good)
  exact transpose (many (transpose (many inside shift)) offset)

structure Branch where
  rows : Labels
  cols : Labels
  commute : Isotropic rows cols
  independent : Distinct rows cols
  shift : Label
  offset : Label

def Branch.apply (branch : Branch) (left right last : Plane) : Plane := fun row col =>
  ∑ arg, let top := branch.rows arg + branch.shift
         let bot := branch.cols arg + branch.offset
         left (top 0) (-bot 0) * right (top 1) (-bot 1) * last (top 2) (-bot 2) *
           probeAt row col (top 3) (bot 3)

theorem branchInside (checked : Checked) (branch : Branch) {left right last}
    (lhs : Inside left) (rhs : Inside right) (final : Inside last) : Inside (branch.apply left right last) := by
  obtain ⟨result, inside, eq⟩ := stabilizer checked _ _ branch.commute branch.independent _ _ _
    (translated (reflect lhs) (branch.shift 0) (branch.offset 0))
    (translated (reflect rhs) (branch.shift 1) (branch.offset 1))
    (translated (reflect final) (branch.shift 2) (branch.offset 2))
  convert translated inside (-branch.shift 3) (-branch.offset 3) using 1
  funext row col
  have change := pairChange result (probeAt row col)
    (fun arg => (arg.1 + branch.shift 3,arg.2 + branch.offset 3))
    (fun arg => (arg.1 + -branch.shift 3,arg.2 + -branch.offset 3)) (by rintro ⟨top,bot⟩; simp)
  have spec := eq (fun top bot => probeAt row col (top + branch.shift 3) (bot + branch.offset 3))
  rw [change] at spec
  simpa [Branch.apply, pairing, probeAt, ite_and] using spec

end P100.Exact
