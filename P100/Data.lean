module
public import P100.Binary0
public import P100.Binary1
public import P100.Binary2
public import P100.Binary3
public import P100.Binary4
public import P100.Binary5
public import P100.Binary6
public import P100.Binary7
public import P100.Binary8
public import P100.Ternary0
public import P100.Ternary1
public import P100.Ternary2
public import P100.Ternary3
public import P100.Ternary4
public import P100.Ternary5
public import P100.Ternary6
public import P100.Ternary7
public import P100.Ternary8
public import P100.Ternary9
public import P100.Ternary10
public import P100.Ternary11
public import P100.Ternary12
public import P100.Ternary13
@[expose] public section
namespace P100.Exact
def entries := batchBinary0 ++ batchBinary1 ++ batchBinary2 ++ batchBinary3 ++ batchBinary4 ++ batchBinary5 ++ batchBinary6 ++ batchBinary7 ++ batchBinary8 ++ batchTernary0 ++ batchTernary1 ++ batchTernary2 ++ batchTernary3 ++ batchTernary4 ++ batchTernary5 ++ batchTernary6 ++ batchTernary7 ++ batchTernary8 ++ batchTernary9 ++ batchTernary10 ++ batchTernary11 ++ batchTernary12 ++ batchTernary13
theorem verified : entries.all Entry.check = true := by
  simp only [entries, List.all_append, Bool.true_and, validBinary0, validBinary1, validBinary2, validBinary3, validBinary4, validBinary5, validBinary6, validBinary7, validBinary8, validTernary0, validTernary1, validTernary2, validTernary3, validTernary4, validTernary5, validTernary6, validTernary7, validTernary8, validTernary9, validTernary10, validTernary11, validTernary12, validTernary13]
end P100.Exact
