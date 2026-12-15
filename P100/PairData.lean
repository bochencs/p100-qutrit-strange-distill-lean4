module
public import P100.Pair0
public import P100.Pair4
public import P100.Pair16
public import P100.Pair18
public import P100.Pair24
public import P100.Pair26
public import P100.Pair32
public import P100.Pair33
public import P100.Pair36
public import P100.Pair38
public import P100.Pair52
public import P100.Pair53
public import P100.Pair60
public import P100.Pair61
public import P100.Pair62
public import P100.Pair65
public import P100.Pair67
public import P100.Pair73
public import P100.Pair75
public import P100.Pair245
public import P100.Pair251
public import P100.Pair252
public import P100.Pair257
public import P100.Pair333
public import P100.Pair339
public import P100.Pair345
public import P100.Pair346
@[expose] public section
namespace P100.Exact
set_option maxHeartbeats 0
theorem allRows : ∀ idx ∈ firsts, ∃ cert, testRow idx seconds cert = true := by
  intro idx mem
  simp only [firsts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, row0⟩
  · exact ⟨_, row4⟩
  · exact ⟨_, row16⟩
  · exact ⟨_, row18⟩
  · exact ⟨_, row24⟩
  · exact ⟨_, row26⟩
  · exact ⟨_, row32⟩
  · exact ⟨_, row33⟩
  · exact ⟨_, row36⟩
  · exact ⟨_, row38⟩
  · exact ⟨_, row52⟩
  · exact ⟨_, row53⟩
  · exact ⟨_, row60⟩
  · exact ⟨_, row61⟩
  · exact ⟨_, row62⟩
  · exact ⟨_, row65⟩
  · exact ⟨_, row67⟩
  · exact ⟨_, row73⟩
  · exact ⟨_, row75⟩
  · exact ⟨_, row245⟩
  · exact ⟨_, row251⟩
  · exact ⟨_, row252⟩
  · exact ⟨_, row257⟩
  · exact ⟨_, row333⟩
  · exact ⟨_, row339⟩
  · exact ⟨_, row345⟩
  · exact ⟨_, row346⟩
end P100.Exact
