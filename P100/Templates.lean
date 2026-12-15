module
public import P100.Graph
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def Graph.sign (graph : Graph) : Graph :=
  ⟨-graph.ab, -graph.ac, -graph.ad, graph.bc, graph.bd, graph.cd⟩

theorem atSign {graph} (sound : Sound graph) : Sound graph.sign := by
  intro left right last lhs rhs final
  obtain ⟨result, inside, eq⟩ := sound (reversePlane lhs) rhs final
  refine ⟨result, inside, fun probe => ?_⟩
  rw [← eq]
  let change : Quad → Quad := fun arg => (-arg.1,arg.2)
  apply reindex change change (by rintro ⟨top,mid,bot,out⟩; simp [change])
  rintro ⟨top,mid,bot,out⟩
  simp only [change, unroll, graphForm, Graph.sign]
  ring_nf

theorem expandPair (fn : Form) (probe : Plane) :
    pairing (fun row col => ∑ top, ∑ mid, fn row col top mid) probe =
    sum4 (fun row col top mid => fn row col top mid * probe row col) := by
  simp only [pairing, sum4, Finset.sum_mul]

def star : Graph := ⟨0,0,1,0,1,1⟩
def chain : Graph := ⟨1,0,0,1,0,1⟩
def square : Graph := ⟨0,1,1,1,-1,0⟩

theorem starSound : Sound star := by
  intro left right last lhs rhs final
  refine ⟨_, convolution (convolution (transpose lhs) (transpose rhs)) (transpose final), fun probe => ?_⟩
  simp only [conv, pairing, Finset.sum_mul]
  change _ = sum4 (fun row col key val => left val row * right (key - val) row *
    last (col - key) row * probe row col)
  apply reindex (fun ⟨top,mid,bot,out⟩ => (out,top+mid+bot,top+mid,top))
    (fun ⟨row,col,key,val⟩ => (val,key-val,col-key,row))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩
  simp [unroll, graphForm, star]

theorem chainSound : Sound chain := by
  intro left right last lhs rhs final
  have inner := convolution (reflect (transpose lhs)) rhs
  refine ⟨_, transpose (convolution (reflect (transpose inner)) final), fun probe => ?_⟩
  simp only [conv, pairing, Finset.sum_mul]
  change _ = sum4 (fun row col key val => left (-val) (-key) * right (-key) (col-val) *
    last col (row-key) * probe row col)
  let change : Quad → Quad := fun ⟨top,mid,bot,out⟩ => (out,bot,-mid,-top)
  apply reindex change (fun ⟨row,col,key,val⟩ => (-val,-key,col,row))
  · rintro ⟨top,mid,bot,out⟩; simp [change]
  rintro ⟨top,mid,bot,out⟩
  simp [change, unroll, graphForm, chain, add_comm]

theorem squareSound (checked : Checked) : Sound square := by
  intro left right last lhs rhs final
  have inside := perfect checked lhs rhs (reflect (transpose final))
  refine ⟨_, transpose (reflect inside), fun probe => ?_⟩
  rw [expandPair]
  apply reindex (fun ⟨top,mid,bot,out⟩ => (out,top-mid,top,bot+out))
    (fun ⟨row,col,key,val⟩ => (key,key-col,val-row,row))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩
  have twice : ∀ val : Trit, val + val = -val := by decide +kernel
  have coord : -(bot + out) - -out = -bot := by ring
  have col : bot + out - -out = bot - out := by rw [sub_neg_eq_add, add_assoc, twice, sub_eq_add_neg]
  have row : -top - (top - mid) = top + mid := by
    calc
      _ = -(top + top) + mid := by ring
      _ = _ := by rw [twice, neg_neg]
  simp only [unroll, graphForm, square, coord, col, row]
  ring_nf

end P100.Exact
