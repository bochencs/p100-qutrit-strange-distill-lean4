module
public import P100.Projection
@[expose] public noncomputable section
namespace P100.Exact
open Module LinearMap
open scoped Classical
set_option maxHeartbeats 0
variable {count : ℕ} (table : Tableau count)

def Tableau.chart : Label ≃ₗ[Trit] range table.project :=
  LinearEquiv.ofFinrankEq _ _ (by rw [projectedRank]; simp [Label, Word])

def Tableau.reduced (shift : Phase) : Branch where
  rows arg := (table.chart arg).val.1
  cols arg := (table.chart arg).val.2
  shift := shift.1
  offset := shift.2
  commute := by
    intro one two
    exact sub_eq_zero.mp (projectedIso table _ (table.chart one).property _ (table.chart two).property)
  independent := by
    intro one two first second
    exact table.chart.injective (Subtype.ext (Prod.ext first second))

abbrev Fiber (target : Word count) := {arg // table.syndrome arg = target}

def Tableau.offsetEquiv {target} (anchor : Fiber table target) : ker table.syndrome ≃ Fiber table target where
  toFun arg := ⟨arg.val + anchor.val, by rw [map_add, show table.syndrome arg.val = 0 from arg.property,
    zero_add, anchor.property]⟩
  invFun arg := ⟨arg.val - anchor.val, by rw [mem_ker, map_sub, arg.property, anchor.property, sub_self]⟩
  left_inv arg := Subtype.ext (add_sub_cancel_right _ _)
  right_inv arg := Subtype.ext (sub_add_cancel _ _)

theorem fiberSum (target : Word count) (anchor : Fiber table target) (fn : Phase → ℝ) :
    (∑ arg : Fiber table target, fn (table.external arg)) =
    (Fintype.card (ker table.project) : ℝ) *
      ∑ key, fn ((table.chart key).val + table.external anchor) := by
  classical
  have chosen (key : Label) : ∃ arg, table.project arg = (table.chart key).val := (table.chart key).property
  choose pick picked using chosen
  let forward : ker table.project × Label → ker table.syndrome := fun pair => pair.1.val + pick pair.2
  have image (pair) : table.project (forward pair) = (table.chart pair.2).val := by
    unfold forward
    rw [map_add, show table.project pair.1.val = 0 from pair.1.property, zero_add, picked]
  have bij : Function.Bijective forward := by
    constructor
    · rintro ⟨one,first⟩ ⟨two,second⟩ eq
      have same := congrArg table.project eq
      rw [image, image] at same
      have keys : first = second := table.chart.injective (Subtype.ext same)
      subst second
      exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
    intro arg
    obtain ⟨key, eq⟩ := table.chart.surjective ⟨table.project arg, arg, rfl⟩
    have same : table.project (pick key) = table.project arg := by rw [picked, eq]
    exact ⟨(⟨arg - pick key, by rw [mem_ker, map_sub, same, sub_self]⟩, key), sub_add_cancel _ _⟩
  rw [← Equiv.sum_comp (table.offsetEquiv anchor), ← Equiv.sum_comp (Equiv.ofBijective forward bij),
    Fintype.sum_prod_type]
  have rep (free : ker table.project) (key : Label) :
      table.external (table.offsetEquiv anchor (forward (free,key))) =
        (table.chart key).val + table.external anchor := by
    change table.external ((forward (free,key)).val + anchor.val) = _
    rw [map_add]; exact congrArg (· + table.external anchor) (image (free,key))
  simp only [Equiv.ofBijective_apply, rep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def amplitude (left right last : Plane) (row col : Trit) (point : Phase) :=
  left (point.1 0) (-point.2 0) * right (point.1 1) (-point.2 1) * last (point.1 2) (-point.2 2) *
    probeAt row col (point.1 3) (point.2 3)

def Tableau.output (target : Word count) (shift : Phase) (left right last : Plane) : Plane := fun row col =>
  ∑ arg : Fiber table target, amplitude left right last row col (table.external arg + shift)

theorem projectedTree (target : Word count) (shift : Phase) {left right last}
    (lhs : Tree left) (rhs : Tree right) (final : Tree last) :
    Tree (table.output target shift left right last) := by
  classical
  by_cases possible : Nonempty (Fiber table target)
  · obtain ⟨anchor⟩ := possible
    convert Tree.weight (Fintype.card (ker table.project) : ℝ) (by positivity)
      (Tree.branch (table.reduced (table.external anchor + shift)) lhs rhs final) using 1
    funext row col
    have eq := fiberSum table target anchor (fun point => amplitude left right last row col (point + shift))
    simpa only [Tableau.output, Pi.smul_apply, smul_eq_mul, add_assoc, Branch.apply, Tableau.reduced,
      amplitude, Prod.fst_add, Prod.snd_add, Pi.add_apply] using eq
  · have : IsEmpty (Fiber table target) := not_nonempty_iff.mp possible
    convert Tree.weight 0 le_rfl Tree.ancilla using 1
    funext row col
    simp [Tableau.output]

end P100.Exact
