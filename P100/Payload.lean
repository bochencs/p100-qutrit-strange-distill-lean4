module
public import P100.Data
meta import Lean.Elab.BuiltinTerm
meta import Lean.Data.Json.FromToJson.Basic

open Lean Elab Term

namespace P100.Exact
set_option maxRecDepth 16384
set_option maxHeartbeats 0

elab "witnesses%" src:term : term => do
  let .lit (.strVal raw) ← elabTerm src (some (mkConst ``String))
    | throwError "expected JSON string literal"
  let .ok json := Json.parse raw | throwError "invalid JSON"
  let .ok payload := (fromJson? json : Except String (List (Nat × List (Nat × Nat))))
    | throwError "invalid certificate shape"
  let chunks := (List.range ((payload.length + 31) / 32)).map fun idx => (payload.drop (idx * 32)).take 32
  return toExpr chunks

@[expose] public noncomputable section

def binaryPayload : List (ℕ × List (ℕ × ℕ)) := List.flatten (witnesses% (include_str "../cone.json"))
def ternaryPayload : List (ℕ × List (ℕ × ℕ)) := List.flatten (witnesses% (include_str "../ternary.json"))

def payload (entry : Entry) := (entry.scale, entry.terms)

theorem jsonBinding : entries.map payload = binaryPayload ++ ternaryPayload ∧
    binaryPayload.length = 853 ∧ ternaryPayload.length = 1338 := by decide +kernel

theorem jsonVerified : ∀ item ∈ binaryPayload ++ ternaryPayload,
    ∃ entry ∈ entries, payload entry = item ∧ entry.check = true := by
  rw [← jsonBinding.1]
  intro item mem
  obtain ⟨entry, included, eq⟩ := List.mem_map.mp mem
  exact ⟨entry, included, eq, List.all_eq_true.mp verified _ included⟩

#print axioms jsonBinding
#print axioms jsonVerified
end
end P100.Exact
