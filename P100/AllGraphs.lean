module
public import P100.Components
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

def initialGraph : Fin 6 → Graph := ![emptyGraph, innerEdge, outerEdge, twoEdges, innerFork, outerFork]
def componentCode (idx : ℕ) : Fin 6 × List (Fin 5) := (if idx < 108 then (if idx < 34 then (if idx < 15 then (if idx < 6 then (if idx < 3 then (if idx < 1 then (0, []) else (if idx < 2 then (1, []) else (1, [4]))) else (if idx < 4 then (1, [1]) else (if idx < 5 then (4, []) else (4, [0, 4, 0])))) else (if idx < 9 then (if idx < 7 then (1, [1, 4]) else (if idx < 8 then (4, [0, 4, 0, 1]) else (4, [4]))) else (if idx < 11 then (if idx < 10 then (2, [1, 0]) else (5, [0, 1, 3, 2, 2])) else (if idx < 12 then (5, [0, 1, 3, 3, 2]) else (5, [0, 3, 2, 2]))))) else (if idx < 27 then (if idx < 20 then (if idx < 18 then (5, [0, 3, 3, 2]) else (if idx < 19 then (2, [1, 0, 4]) else (5, [0, 1, 3, 2, 0, 2]))) else (if idx < 21 then (5, [0, 1, 3, 2, 2, 4]) else (if idx < 24 then (5, [0, 3, 3, 2, 4]) else (5, [0, 3, 2, 2, 4])))) else (if idx < 30 then (if idx < 28 then (1, [1, 0]) else (if idx < 29 then (4, [0]) else (4, [0, 4]))) else (if idx < 32 then (if idx < 31 then (4, [0, 1]) else (4, [2])) else (if idx < 33 then (4, [2, 2, 0, 1]) else (4, [0, 1, 4])))))) else (if idx < 63 then (if idx < 56 then (if idx < 45 then (if idx < 35 then (4, [2, 2, 0]) else (if idx < 36 then (4, [2, 4]) else (3, [1, 0]))) else (if idx < 54 then (3, [1, 0, 4]) else (if idx < 55 then (1, [1, 4, 0]) else (4, [4, 0, 4])))) else (if idx < 59 then (if idx < 57 then (4, [4, 0]) else (if idx < 58 then (4, [0, 1, 4, 0]) else (4, [2, 2]))) else (if idx < 61 then (if idx < 60 then (4, [2, 4, 0]) else (4, [4, 0, 1])) else (if idx < 62 then (4, [2, 4, 0, 1]) else (4, [2, 2, 4]))))) else (if idx < 87 then (if idx < 82 then (if idx < 72 then (3, [1, 4, 0]) else (if idx < 81 then (3, [1, 4, 0, 4]) else (2, [1]))) else (if idx < 83 then (5, [0, 1, 3, 2, 2, 0]) else (if idx < 84 then (5, [0, 1, 3, 3, 2, 0]) else (3, [1])))) else (if idx < 92 then (if idx < 90 then (3, [1, 4]) else (if idx < 91 then (5, [0, 1]) else (5, [0, 1, 3]))) else (if idx < 100 then (if idx < 99 then (5, [0, 1, 3, 3]) else (5, [0, 1, 4])) else (if idx < 101 then (5, [0, 1, 3, 2, 0]) else (5, [0, 1, 3, 4]))))))) else (if idx < 270 then (if idx < 189 then (if idx < 168 then (if idx < 163 then (if idx < 135 then (5, [0, 3, 2, 2, 0]) else (if idx < 162 then (5, [0, 3, 3, 2, 0]) else (2, [1, 0, 4, 0]))) else (if idx < 164 then (5, [0, 1, 3, 2, 0, 2, 0]) else (if idx < 165 then (5, [0, 1, 3, 2, 2, 4, 0]) else (3, [1, 0, 4, 0])))) else (if idx < 173 then (if idx < 171 then (3, [1, 0, 4, 0, 4]) else (if idx < 172 then (5, [0, 1, 4, 0]) else (5, [0, 1, 3, 2]))) else (if idx < 181 then (if idx < 180 then (5, [0, 1, 3, 4, 0]) else (5, [0, 1, 4, 0, 4])) else (if idx < 182 then (5, [0, 1, 3, 4, 0, 4]) else (5, [0, 1, 3, 2, 4]))))) else (if idx < 249 then (if idx < 244 then (if idx < 216 then (5, [0, 3, 3, 2, 4, 0]) else (if idx < 243 then (5, [0, 3, 2, 2, 4, 0]) else (2, []))) else (if idx < 245 then (3, []) else (if idx < 246 then (3, [4]) else (5, [0, 1, 3, 2, 2, 0, 1])))) else (if idx < 258 then (if idx < 252 then (5, [0, 1, 3, 3, 2, 0, 1]) else (if idx < 255 then (5, [0]) else (5, [0, 3]))) else (if idx < 264 then (if idx < 261 then (5, [0, 3, 3]) else (5, [0, 4])) else (if idx < 267 then (5, [0, 3, 3, 4]) else (5, [0, 3, 4])))))) else (if idx < 495 then (if idx < 432 then (if idx < 351 then (if idx < 297 then (5, [0, 3, 2, 2, 0, 1]) else (if idx < 324 then (5, [0, 3, 3, 2, 0, 1]) else (5, []))) else (if idx < 378 then (5, [3]) else (if idx < 405 then (5, [3, 3]) else (5, [0, 4, 0])))) else (if idx < 487 then (if idx < 459 then (5, [0, 3, 2, 0, 1]) else (if idx < 486 then (5, [0, 3, 4, 0]) else (2, [1, 0, 4, 0, 1]))) else (if idx < 489 then (if idx < 488 then (3, [1, 0, 4, 0, 1]) else (3, [1, 0, 4, 0, 1, 4])) else (if idx < 492 then (5, [0, 1, 3, 2, 0, 2, 0, 1]) else (5, [0, 1, 3, 2, 2, 4, 0, 1]))))) else (if idx < 540 then (if idx < 504 then (if idx < 498 then (5, [0, 3, 2, 3]) else (if idx < 501 then (5, [0, 3, 2]) else (5, [0, 3, 2, 3, 3]))) else (if idx < 510 then (if idx < 507 then (5, [0, 3, 2, 3, 4]) else (5, [0, 3, 2, 3, 3, 4])) else (if idx < 513 then (5, [0, 3, 2, 4]) else (5, [0, 3, 3, 2, 4, 0, 1])))) else (if idx < 621 then (if idx < 567 then (5, [0, 3, 2, 2, 4, 0, 1]) else (if idx < 594 then (5, [0, 4, 0, 1]) else (5, [0, 3, 2, 0]))) else (if idx < 675 then (if idx < 648 then (5, [0, 3, 4, 0, 1]) else (5, [0, 3, 2, 3, 4, 0])) else (if idx < 702 then (5, [0, 3, 2, 3, 3, 4, 0]) else (5, [0, 3, 2, 4, 0]))))))))
def assemble (code : Fin 6 × List (Fin 5)) := code.2.foldl transition (initialGraph code.1)

theorem disconnected : ∀ ab ac ad bc bd cd : Trit, let graph : Graph := ⟨ab,ac,ad,bc,bd,cd⟩
    graph.connected ≠ true → assemble (componentCode graph.number) = graph := by decide +kernel

theorem allGraphs (checked : Checked) (graph : Graph) : Sound graph := by
  by_cases linked : graph.connected = true
  · exact graphSound checked graph linked
  have initial (key : Fin 6) : Sound (initialGraph key) := by
    fin_cases key
    · exact emptySound
    · exact innerSound
    · exact outerSound
    · exact twoSound
    · exact inForkSound
    · exact outForkSound
  have step (base : Graph) (good : Sound base) (gen : Fin 5) : Sound (transition base gen) := by
    fin_cases gen
    · exact atAB good
    · exact atBC good
    · exact atFirst good
    · exact atFourth good
    · exact atSign good
  have build (path : List (Fin 5)) (base : Graph) (good : Sound base) : Sound (path.foldl transition base) := by
    induction path generalizing base with
    | nil => exact good
    | cons gen rest ih => exact ih _ (step _ good gen)
  have eq : assemble (componentCode graph.number) = graph := disconnected _ _ _ _ _ _ linked
  rw [← eq]
  intro lhs rhs final
  exact build (componentCode graph.number).2 _ (initial (componentCode graph.number).1) lhs rhs final

def probeAt (row col : Trit) : Plane := fun top bot => if top = row ∧ bot = col then 1 else 0
def contract (graph : Graph) (left right last : Plane) : Plane := fun row col =>
  sum4 (graphForm graph left right last (probeAt row col))

theorem contraction (checked : Checked) (graph : Graph) {left right last}
    (lhs : Inside left) (rhs : Inside right) (final : Inside last) : Inside (contract graph left right last) := by
  obtain ⟨result, inside, eq⟩ := allGraphs checked graph lhs rhs final
  convert inside using 1
  funext row col
  unfold contract
  rw [eq]
  simp [pairing, probeAt, ite_and]

end P100.Exact
