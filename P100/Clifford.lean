module
public import P100.Postselection
@[expose] public noncomputable section
namespace P100.Exact
open Module LinearMap
variable {count : ℕ}

abbrev Register (count : ℕ) := Phase × Word count × Module.Dual Trit (Word count)
def bracket (one two : Register count) := symplectic one.1 two.1 + two.2.2 one.2.1 - one.2.2 two.2.1

structure Clifford (count : ℕ) where
  action : Register count ≃ₗ[Trit] Register count
  symplecticAction : ∀ one two, bracket (action one) (action two) = bracket one two
  displacement : Register count

def prepare (count : ℕ) : Params count →ₗ[Trit] Register count where
  toFun arg := ((arg.1,0),arg.2,0)
  map_add' := by intros; simp
  map_smul' := by intros; simp

def Clifford.tableau (gate : Clifford count) : Tableau count :=
  let image := gate.action.toLinearMap.comp (prepare count)
  { external := (fst _ _ _).comp image
    syndrome := (fst _ _ _).comp ((snd _ _ _).comp image)
    momentum := (snd _ _ _).comp ((snd _ _ _).comp image)
    distinct := by
      intro one two first second third
      have eq : gate.action (prepare count one) = gate.action (prepare count two) :=
        Prod.ext first (Prod.ext second third)
      have same := gate.action.injective eq
      exact Prod.ext (congrArg (fun arg : Register count => arg.1.1) same)
        (congrArg (fun arg : Register count => arg.2.1) same)
    isotropic := by
      intro one two
      change bracket (gate.action (prepare count one)) (gate.action (prepare count two)) = 0
      rw [gate.symplecticAction]
      simp [bracket, prepare, symplectic] }

def Clifford.post (gate : Clifford count) (outcome : Word count) (left right last : Plane) :=
  gate.tableau.output (outcome - gate.displacement.2.1) gate.displacement.1 left right last

theorem cliffordTree (gate : Clifford count) (outcome : Word count) {left right last}
    (lhs : Tree left) (rhs : Tree right) (final : Tree last) : Tree (gate.post outcome left right last) :=
  projectedTree _ _ _ lhs rhs final

inductive Protocol : Plane → Prop
  | leaf (noise : ℝ) : noise ∈ Set.Icc (3 / 8 : ℝ) 1 → Protocol (wigner (noisy noise))
  | free : Protocol line
  | node {size : ℕ} (gate : Clifford size) (outcome : Word size) {left right last} :
      Protocol left → Protocol right → Protocol last → Protocol (gate.post outcome left right last)
  | mix {left right} : Protocol left → Protocol right → Protocol (left + right)
  | scale {plane} (factor : ℝ) : 0 ≤ factor → Protocol plane → Protocol (factor • plane)

theorem Protocol.tree {plane} (protocol : Protocol plane) : Tree plane := by
  induction protocol with
  | leaf noise range => exact .source noise range
  | free => exact .ancilla
  | node gate outcome _ _ _ lhs rhs final => exact cliffordTree gate outcome lhs rhs final
  | mix _ _ lhs rhs => exact .accept lhs rhs
  | scale factor nonneg _ ih => exact .weight factor nonneg ih

end P100.Exact
