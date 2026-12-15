module
public import P100.Classification
public import P100.Overlap
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def emptyGraph : Graph := ⟨0,0,0,0,0,0⟩
def innerEdge : Graph := ⟨1,0,0,0,0,0⟩
def outerEdge : Graph := ⟨0,0,0,0,0,1⟩
def twoEdges : Graph := ⟨1,0,0,0,0,1⟩
def innerFork : Graph := ⟨1,1,0,0,0,0⟩
def outerFork : Graph := ⟨0,0,0,0,1,1⟩

theorem weighted (weight : ℝ) (result probe : Plane) :
    pairing (fun row col => weight * result row col) probe = weight * pairing result probe := by
  simp only [pairing, Finset.mul_sum, mul_assoc]

theorem probeStripe (probe : Plane) : pairing stripe probe = marginal probe := by
  simp [stripe, marginal, pairing]

theorem emptySound : Sound emptyGraph := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside (weightInside (weightInside stripeInside (marginalNonneg final))
    (marginalNonneg rhs)) (marginalNonneg lhs), fun probe => ?_⟩
  rw [weighted, weighted, weighted, probeStripe]
  simp [sum4, graphForm, emptyGraph, marginal, Finset.sum_mul, mul_assoc]
  simp [Finset.mul_sum]

theorem innerSound : Sound innerEdge := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside (weightInside stripeInside (marginalNonneg final))
    (nonnegative lhs (transpose rhs)), fun probe => ?_⟩
  rw [weighted, weighted, probeStripe]
  simp [sum4, graphForm, innerEdge, marginal, pairing, Finset.sum_mul, mul_assoc]
  simp [Finset.mul_sum]

theorem outerSound : Sound outerEdge := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside (weightInside (transpose final) (marginalNonneg rhs))
    (marginalNonneg lhs), fun probe => ?_⟩
  rw [weighted, weighted]
  unfold pairing
  rw [Finset.sum_comm (f := fun row col => last col row * probe row col)]
  simp [sum4, graphForm, outerEdge, marginal, Finset.sum_mul, mul_assoc]
  simp [Finset.mul_sum]

theorem twoSound : Sound twoEdges := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside (transpose final) (nonnegative lhs (transpose rhs)), fun probe => ?_⟩
  rw [weighted]
  unfold pairing
  rw [Finset.sum_comm (f := fun row col => last col row * probe row col)]
  simp [sum4, graphForm, twoEdges, Finset.sum_mul, mul_assoc]
  simp [Finset.mul_sum]

theorem inForkSound : Sound innerFork := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside stripeInside (nonnegative lhs (convolution (transpose rhs) (transpose final))),
    fun probe => ?_⟩
  rw [weighted, probeStripe]
  simp only [pairing, conv, marginal, Finset.sum_mul, Finset.mul_sum]
  change _ = sum4 (fun val row col key => left row col * (right key row * last (col-key) row) * probe val 0)
  apply reindex (fun ⟨top,mid,bot,out⟩ => (out,top,mid+bot,mid))
    (fun ⟨val,row,col,key⟩ => (row,key,col-key,val))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩; simp [unroll, graphForm, innerFork, mul_assoc]

theorem outForkSound : Sound outerFork := by
  intro left right last lhs rhs final
  refine ⟨_, weightInside (convolution (transpose rhs) (transpose final)) (marginalNonneg lhs),
    fun probe => ?_⟩
  rw [weighted]
  simp only [pairing, conv, marginal, Finset.sum_mul, Finset.mul_sum]
  change _ = sum4 (fun row col key top => left top 0 * (right key row * last (col-key) row * probe row col))
  apply reindex (fun ⟨top,mid,bot,out⟩ => (out,mid+bot,mid,top))
    (fun ⟨row,col,key,top⟩ => (top,key,col-key,row))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩; simp [unroll, graphForm, outerFork, mul_assoc]

end P100.Exact
