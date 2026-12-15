module
public import P100.Reductions
@[expose] public section
namespace P100.Exact
set_option maxHeartbeats 0

def slide : Fin 9 → Fin 9 := ![1,2,0,4,5,3,7,8,6]
def flip : Fin 9 → Fin 9 := ![0,2,1,6,8,7,3,5,4]

def times (map : Fin 9 → Fin 9) (count : Fin 3) : Fin 9 → Fin 9 :=
  if count = 0 then id else if count = 1 then map else map ∘ map

def localMap (slope offset : Fin 3) := times (move 2) slope ∘ times slide offset
def jointMap (rev : Bool) (shift : Fin 3) := times (move 0) shift ∘ (if rev then flip else id)

theorem reduceFirst : ∀ idx : Id, let info := firstInfo idx
    info.1 ∈ firsts ∧ ∀ pos, ray idx pos = ray info.1
      (localMap info.2.1 info.2.2.1 (jointMap info.2.2.2.1 info.2.2.2.2 pos)) := by
  decide +kernel

theorem reduceSecond : ∀ idx : Id, let info := secondInfo idx
    info.1 ∈ seconds ∧ ∀ pos, ray idx pos = ray info.1 (localMap info.2.1 info.2.2.1 pos) := by
  decide +kernel

end P100.Exact
