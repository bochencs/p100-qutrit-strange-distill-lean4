module
public import P100.Closure
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

abbrev Plane := Trit → Trit → ℝ
def point (row col : Trit) := Fin.ofNat 9 (3 * row.val + col.val)
def pos (key : Point) : Trit := (key.val / 3 : ℕ)
def mom (key : Point) : Trit := (key.val % 3 : ℕ)
def flat (plane : Plane) : Coordinates := fun key => plane (pos key) (mom key)
def grid (vector : Coordinates) : Plane := fun row col => vector (point row col)
def Inside (plane : Plane) := Hull (flat plane)

theorem decode : ∀ row col, pos (point row col) = row ∧ mom (point row col) = col := by decide +kernel
theorem encode : ∀ key, point (pos key) (mom key) = key := by decide +kernel
theorem flatten (vector : Coordinates) : flat (grid vector) = vector := by
  funext key; simp [flat, grid, encode]
theorem reshape (plane : Plane) : grid (flat plane) = plane := by
  funext row col; simp [flat, grid, (decode row col).1, (decode row col).2]

theorem insideMap {plane : Plane} (inside : Inside plane) (gen : Fin 4) (fn : Plane)
    (eq : ∀ key, fn (pos key) (mom key) = plane (pos (move gen key)) (mom (move gen key))) :
    Inside fn := by
  have same : flat fn = flat plane ∘ move gen := funext eq
  unfold Inside; rw [same]; exact moveHull gen inside

theorem transpose {plane} (inside : Inside plane) : Inside (fun row col => plane col row) := by
  apply insideMap inside 1
  have eq : ∀ key, pos (move 1 key) = mom key ∧ mom (move 1 key) = pos key := by decide +kernel
  intro key; rw [(eq key).1, (eq key).2]

theorem shear {plane} (inside : Inside plane) : Inside (fun row col => plane row (col + row)) := by
  apply insideMap inside 2
  have eq : ∀ key, pos (move 2 key) = pos key ∧ mom (move 2 key) = mom key + pos key := by decide +kernel
  intro key; rw [(eq key).1, (eq key).2]

theorem reflect {plane} (inside : Inside plane) : Inside (fun row col => plane row (-col)) := by
  apply insideMap inside 3
  have eq : ∀ key, pos (move 3 key) = pos key ∧ mom (move 3 key) = -mom key := by decide +kernel
  intro key; rw [(eq key).1, (eq key).2]

theorem reversePlane {plane} (inside : Inside plane) : Inside (fun row col => plane (-row) (-col)) :=
  transpose (reflect (transpose (reflect inside)))

theorem subtractShear {plane} (inside : Inside plane) : Inside (fun row col => plane row (col - row)) := by
  convert reflect (shear (reflect inside)) using 1
  funext row col; congr 1; ring

def conv (left right : Plane) : Plane := fun row col => ∑ key, left row key * right row (col - key)

theorem convolution {left right} (first : Inside left) (second : Inside right) : Inside (conv left right) := by
  unfold Inside
  convert binaryClosure first second using 1
  funext key
  have all : (Finset.univ : Finset Trit) = {0,1,2} := by decide +kernel
  have idx : ∀ val : Point, let base := val.val / 3 * 3
    Fin.ofNat 9 base = point (pos val) 0 ∧
    Fin.ofNat 9 (base + 1) = point (pos val) 1 ∧
    Fin.ofNat 9 (base + 2) = point (pos val) 2 ∧
    Fin.ofNat 9 (base + (val.val + 2) % 3) = point (pos val) (mom val - 1) ∧
    Fin.ofNat 9 (base + (val.val + 1) % 3) = point (pos val) (mom val - 2) := by decide +kernel
  obtain ⟨one,two,three,four,five⟩ := idx key
  have onPoint (row col) : flat right (point row col) = right row col := congrFun (congrFun (reshape right) row) col
  have atPoint (row col) : flat left (point row col) = left row col := congrFun (congrFun (reshape left) row) col
  unfold product
  dsimp only
  rw [one,two,three,four,five,onPoint,onPoint,atPoint,atPoint,atPoint]
  have nz : (0 : Trit) ≠ 1 := by decide
  have diff : (0 : Trit) ≠ 2 := by decide
  have ne : (1 : Trit) ≠ 2 := by decide
  simp [flat, conv, all, nz, diff, ne, add_assoc]

def planeEquiv : (Trit × Trit) ≃ Point :=
  ⟨fun pair => point pair.1 pair.2, fun key => (pos key, mom key),
    fun _ => Prod.ext (decode _ _).1 (decode _ _).2, encode⟩

theorem planeSum (fn : Coordinates) : (∑ key, fn key) = ∑ row, ∑ col, fn (point row col) := by
  rw [← Equiv.sum_comp planeEquiv, Fintype.sum_prod_type]; rfl

theorem perfect (checked : Checked) {left right last} (first : Inside left) (second : Inside right)
    (final : Inside last) : Inside (fun row col => ∑ top, ∑ bot,
      left top bot * right (top - row) (bot - col) * last (-top - row) (-bot - col)) := by
  unfold Inside
  convert closed checked first second final using 1
  funext key
  have facts : ∀ (idx : Point) top bot,
      subPoint (point top bot) idx = point (top - pos idx) (bot - mom idx) ∧
      third (point top bot) idx = point (-top - pos idx) (-bot - mom idx) := by decide +kernel
  unfold triple
  rw [planeSum]
  apply Finset.sum_congr rfl; intro top _
  apply Finset.sum_congr rfl; intro bot _
  rw [(facts key top bot).1, (facts key top bot).2]
  have eq (plane : Plane) (row col) : flat plane (point row col) = plane row col :=
    congrFun (congrFun (reshape plane) row) col
  rw [eq, eq, eq]

end P100.Exact
