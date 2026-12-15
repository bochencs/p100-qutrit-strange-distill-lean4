module
public import P100.Solved
public import P100.Closure
public import P100.Data
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact

theorem checked : Checked := by
  intro key nz
  fin_cases key
  · exact (nz rfl).elim
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7
  · exact solved8
  · exact solved9
  · exact solved10
  · exact solved11

theorem ternaryClosure {left right last} (first : Hull left) (second : Hull right) (final : Hull last) :
    Hull (triple left right last) := closed checked first second final

theorem decomposition {entry} (mem : entry ∈ entries) : Hull (liftRow (entry.output ∘ entry.perm)) :=
  entryHull (List.all_eq_true.mp verified _ mem)

#print axioms verified
#print axioms decomposition
#print axioms binaryClosure
#print axioms ternaryClosure

end P100.Exact
