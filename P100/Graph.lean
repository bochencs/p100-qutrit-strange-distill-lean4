module
public import P100.Plane
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

structure Graph where
  ab : Trit
  ac : Trit
  ad : Trit
  bc : Trit
  bd : Trit
  cd : Trit
  deriving DecidableEq

abbrev Quad := Trit × Trit × Trit × Trit
abbrev Form := Trit → Trit → Trit → Trit → ℝ
def sum4 (fn : Form) := ∑ top, ∑ mid, ∑ bot, ∑ out, fn top mid bot out
def unroll (fn : Form) (arg : Quad) := fn arg.1 arg.2.1 arg.2.2.1 arg.2.2.2

theorem reindex {source target : Form} (forward back : Quad → Quad)
    (inv : Function.LeftInverse back forward)
    (same : ∀ arg, unroll source arg = unroll target (forward arg)) : sum4 source = sum4 target := by
  have sum (fn : Form) : sum4 fn = ∑ arg, unroll fn arg := by
    simp only [sum4, Fintype.sum_prod_type, unroll]
  rw [sum, sum, ← Equiv.sum_comp (Equiv.ofBijective forward (Finite.injective_iff_bijective.mp inv.injective)) (unroll target)]
  exact Finset.sum_congr rfl (fun key _ => same key)

def graphForm (graph : Graph) (left right last probe : Plane) : Form := fun top mid bot out =>
  left top (graph.ab * mid + graph.ac * bot + graph.ad * out) *
  right mid (graph.ab * top + graph.bc * bot + graph.bd * out) *
  last bot (graph.ac * top + graph.bc * mid + graph.cd * out) *
  probe out (graph.ad * top + graph.bd * mid + graph.cd * bot)

def pairing (result probe : Plane) := ∑ row, ∑ col, result row col * probe row col
def Sound (graph : Graph) := ∀ {left right last : Plane}, Inside left → Inside right → Inside last →
  ∃ result, Inside result ∧ ∀ probe, sum4 (graphForm graph left right last probe) = pairing result probe

theorem pairChange (result probe : Plane) (forward back : Trit × Trit → Trit × Trit)
    (inv : Function.LeftInverse back forward) :
    pairing result (fun row col => probe (forward (row,col)).1 (forward (row,col)).2) =
    pairing (fun row col => result (back (row,col)).1 (back (row,col)).2) probe := by
  have eq (first second : Plane) : pairing first second =
      ∑ key : Trit × Trit, first key.1 key.2 * second key.1 key.2 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [eq, eq]
  symm
  rw [← Equiv.sum_comp (Equiv.ofBijective forward (Finite.injective_iff_bijective.mp inv.injective))]
  apply Finset.sum_congr rfl
  intro key _
  simp only [Equiv.ofBijective_apply, inv key]

def lower (coef : Trit) (plane : Plane) : Plane := fun row col => plane row (col - coef * row)
theorem lowerInside {plane} (inside : Inside plane) (coef : Trit) : Inside (lower coef plane) := by
  have cases3 : ∀ val : Trit, val = 0 ∨ val = 1 ∨ val = -1 := by decide +kernel
  rcases cases3 coef with rfl | rfl | rfl
  · unfold lower; simpa using inside
  · unfold lower; simpa using subtractShear inside
  · unfold lower; simpa using shear inside

theorem lowerPair {result} (inside : Inside result) (coef : Trit) : ∃ output,
    Inside output ∧ ∀ probe, pairing result (lower coef probe) = pairing output probe := by
  refine ⟨lower (-coef) result, lowerInside inside _, fun probe => ?_⟩
  exact pairChange result probe (fun arg => (arg.1, arg.2 - coef * arg.1))
    (fun arg => (arg.1, arg.2 - -coef * arg.1)) (by rintro ⟨row,col⟩; simp [sub_eq_add_neg])

def Graph.first (graph : Graph) : Graph := ⟨graph.ab,graph.ac,graph.ad,
  graph.bc + graph.ab * graph.ac, graph.bd + graph.ab * graph.ad, graph.cd + graph.ac * graph.ad⟩
def Graph.fourth (graph : Graph) : Graph := ⟨graph.ab + graph.ad * graph.bd,
  graph.ac + graph.ad * graph.cd, graph.ad, graph.bc + graph.bd * graph.cd, graph.bd, graph.cd⟩

theorem atFirst {graph} (sound : Sound graph) : Sound graph.first := by
  intro left right last lhs rhs final
  obtain ⟨result, inside, eq⟩ := sound (transpose (subtractShear (transpose lhs)))
    (lowerInside rhs (graph.ab ^ 2)) (lowerInside final (graph.ac ^ 2))
  obtain ⟨output, valid, change⟩ := lowerPair inside (graph.ad ^ 2)
  refine ⟨output, valid, fun probe => ?_⟩
  rw [← change, ← eq]
  symm
  let delta := fun mid bot out => graph.ab * mid + graph.ac * bot + graph.ad * out
  apply reindex (fun arg => (arg.1 - delta arg.2.1 arg.2.2.1 arg.2.2.2, arg.2))
    (fun arg => (arg.1 + delta arg.2.1 arg.2.2.1 arg.2.2.2, arg.2))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩
  simp only [unroll, graphForm, Graph.first, lower, delta]
  ring_nf

theorem atFourth {graph} (sound : Sound graph) : Sound graph.fourth := by
  intro left right last lhs rhs final
  obtain ⟨result, inside, eq⟩ := sound (lowerInside lhs (graph.ad ^ 2))
    (lowerInside rhs (graph.bd ^ 2)) (lowerInside final (graph.cd ^ 2))
  refine ⟨_, transpose (shear (transpose inside)), fun probe => ?_⟩
  have change := pairChange result probe (fun arg => (arg.1 - arg.2, arg.2))
    (fun arg => (arg.1 + arg.2, arg.2)) (by rintro ⟨row,col⟩; simp)
  rw [← change, ← eq]
  symm
  let delta := fun top mid bot => graph.ad * top + graph.bd * mid + graph.cd * bot
  apply reindex (fun arg => (arg.1,arg.2.1,arg.2.2.1,arg.2.2.2 - delta arg.1 arg.2.1 arg.2.2.1))
    (fun arg => (arg.1,arg.2.1,arg.2.2.1,arg.2.2.2 + delta arg.1 arg.2.1 arg.2.2.1))
  · rintro ⟨top,mid,bot,out⟩; simp
  rintro ⟨top,mid,bot,out⟩
  simp only [unroll, graphForm, Graph.fourth, lower, delta]
  ring_nf

def Graph.exchangeAB (graph : Graph) : Graph :=
  ⟨graph.ab, graph.bc, graph.bd, graph.ac, graph.ad, graph.cd⟩
def Graph.exchangeBC (graph : Graph) : Graph :=
  ⟨graph.ac, graph.ab, graph.ad, graph.bc, graph.cd, graph.bd⟩

theorem atAB {graph} (sound : Sound graph) : Sound graph.exchangeAB := by
  intro left right last lhs rhs final
  obtain ⟨result, inside, eq⟩ := sound rhs lhs final
  refine ⟨result, inside, fun probe => ?_⟩
  rw [← eq]
  let swap : Quad → Quad := fun arg => (arg.2.1,arg.1,arg.2.2)
  apply reindex swap swap (fun _ => rfl)
  rintro ⟨top,mid,bot,out⟩
  simp only [swap, unroll, graphForm, Graph.exchangeAB]
  ring_nf

theorem atBC {graph} (sound : Sound graph) : Sound graph.exchangeBC := by
  intro left right last lhs rhs final
  obtain ⟨result, inside, eq⟩ := sound lhs final rhs
  refine ⟨result, inside, fun probe => ?_⟩
  rw [← eq]
  let swap : Quad → Quad := fun arg => (arg.1,arg.2.2.1,arg.2.1,arg.2.2.2)
  apply reindex swap swap (fun _ => rfl)
  rintro ⟨top,mid,bot,out⟩
  simp only [swap, unroll, graphForm, Graph.exchangeBC]
  ring_nf

end P100.Exact
