module
public import P100.Triple
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 0

theorem lineSound {row : Row} (pass : lineTest row = true) : Hull (liftRow row) := by
  have excess := (of_decide_eq_true pass).2.2.2.2.2
  have rest := Hull.scale ((↑(horiz row + vert row + diag row + anti row - total row) : ℝ) * 9)
    (mul_nonneg (by exact_mod_cast sub_nonneg.mpr excess) (by norm_num)) uniformHull
  have eq84 : liftRow (ray 84) = ![1, 1, 1, 0, 0, 0, 0, 0, 0] := by
    have eq : ∀ key, ray 84 key = ![1, 1, 1, 0, 0, 0, 0, 0, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term84 := Hull.scale (↑(row 0 + row 1 + row 2 - horiz row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 0 + row 1 + row 2 - horiz row by unfold horiz least; simp)) (rayHull 84)
  rw [eq84] at term84
  have eq74 : liftRow (ray 74) = ![0, 0, 0, 1, 1, 1, 0, 0, 0] := by
    have eq : ∀ key, ray 74 key = ![0, 0, 0, 1, 1, 1, 0, 0, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term74 := Hull.scale (↑(row 3 + row 4 + row 5 - horiz row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 3 + row 4 + row 5 - horiz row by unfold horiz least; simp)) (rayHull 74)
  rw [eq74] at term74
  have eq73 : liftRow (ray 73) = ![0, 0, 0, 0, 0, 0, 1, 1, 1] := by
    have eq : ∀ key, ray 73 key = ![0, 0, 0, 0, 0, 0, 1, 1, 1] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term73 := Hull.scale (↑(row 6 + row 7 + row 8 - horiz row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 6 + row 7 + row 8 - horiz row by unfold horiz least; simp)) (rayHull 73)
  rw [eq73] at term73
  have eq83 : liftRow (ray 83) = ![1, 0, 0, 1, 0, 0, 1, 0, 0] := by
    have eq : ∀ key, ray 83 key = ![1, 0, 0, 1, 0, 0, 1, 0, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term83 := Hull.scale (↑(row 0 + row 3 + row 6 - vert row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 0 + row 3 + row 6 - vert row by unfold vert least; simp)) (rayHull 83)
  rw [eq83] at term83
  have eq79 : liftRow (ray 79) = ![0, 1, 0, 0, 1, 0, 0, 1, 0] := by
    have eq : ∀ key, ray 79 key = ![0, 1, 0, 0, 1, 0, 0, 1, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term79 := Hull.scale (↑(row 1 + row 4 + row 7 - vert row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 1 + row 4 + row 7 - vert row by unfold vert least; simp)) (rayHull 79)
  rw [eq79] at term79
  have eq75 : liftRow (ray 75) = ![0, 0, 1, 0, 0, 1, 0, 0, 1] := by
    have eq : ∀ key, ray 75 key = ![0, 0, 1, 0, 0, 1, 0, 0, 1] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term75 := Hull.scale (↑(row 2 + row 5 + row 8 - vert row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 2 + row 5 + row 8 - vert row by unfold vert least; simp)) (rayHull 75)
  rw [eq75] at term75
  have eq82 : liftRow (ray 82) = ![1, 0, 0, 0, 1, 0, 0, 0, 1] := by
    have eq : ∀ key, ray 82 key = ![1, 0, 0, 0, 1, 0, 0, 0, 1] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term82 := Hull.scale (↑(row 0 + row 4 + row 8 - diag row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 0 + row 4 + row 8 - diag row by unfold diag least; simp)) (rayHull 82)
  rw [eq82] at term82
  have eq78 : liftRow (ray 78) = ![0, 1, 0, 0, 0, 1, 1, 0, 0] := by
    have eq : ∀ key, ray 78 key = ![0, 1, 0, 0, 0, 1, 1, 0, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term78 := Hull.scale (↑(row 1 + row 5 + row 6 - diag row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 1 + row 5 + row 6 - diag row by unfold diag least; simp)) (rayHull 78)
  rw [eq78] at term78
  have eq77 : liftRow (ray 77) = ![0, 0, 1, 1, 0, 0, 0, 1, 0] := by
    have eq : ∀ key, ray 77 key = ![0, 0, 1, 1, 0, 0, 0, 1, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term77 := Hull.scale (↑(row 2 + row 3 + row 7 - diag row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 2 + row 3 + row 7 - diag row by unfold diag least; simp)) (rayHull 77)
  rw [eq77] at term77
  have eq81 : liftRow (ray 81) = ![1, 0, 0, 0, 0, 1, 0, 1, 0] := by
    have eq : ∀ key, ray 81 key = ![1, 0, 0, 0, 0, 1, 0, 1, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term81 := Hull.scale (↑(row 0 + row 5 + row 7 - anti row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 0 + row 5 + row 7 - anti row by unfold anti least; simp)) (rayHull 81)
  rw [eq81] at term81
  have eq80 : liftRow (ray 80) = ![0, 1, 0, 1, 0, 0, 0, 0, 1] := by
    have eq : ∀ key, ray 80 key = ![0, 1, 0, 1, 0, 0, 0, 0, 1] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term80 := Hull.scale (↑(row 1 + row 3 + row 8 - anti row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 1 + row 3 + row 8 - anti row by unfold anti least; simp)) (rayHull 80)
  rw [eq80] at term80
  have eq76 : liftRow (ray 76) = ![0, 0, 1, 0, 1, 0, 1, 0, 0] := by
    have eq : ∀ key, ray 76 key = ![0, 0, 1, 0, 1, 0, 1, 0, 0] key := by decide +kernel
    funext pos
    fin_cases pos <;> simp [liftRow, eq]
  have term76 := Hull.scale (↑(row 2 + row 4 + row 6 - anti row) : ℝ)
    (by exact_mod_cast (show (0 : ℤ) ≤ row 2 + row 4 + row 6 - anti row by unfold anti least; simp)) (rayHull 76)
  rw [eq76] at term76
  convert Hull.scale (1 / 3) (by norm_num) (Hull.add term76 (Hull.add term80 (Hull.add term81 (Hull.add term77 (Hull.add term78 (Hull.add term82 (Hull.add term75 (Hull.add term79 (Hull.add term83 (Hull.add term73 (Hull.add term74 (Hull.add term84 rest)))))))))))) using 1
  funext pos
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniform, liftRow, total]
  fin_cases pos <;> simp <;> ring

theorem thirdSound {lhs rhs last : ℕ} {others : List ℕ} {certs : List (Option Decomp)}
    (pass : checkThirds lhs rhs others certs = true) (mem : last ∈ others) :
    Hull (triple (liftRow (ray lhs)) (liftRow (ray rhs)) (liftRow (ray last))) := by
  rw [← liftTriple]
  induction others generalizing certs with
  | nil => simp at mem
  | cons head tail ih =>
    cases certs with
    | nil => simp [checkThirds] at pass
    | cons cert rest =>
      obtain ⟨valid, more⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp mem with rfl | later
      · cases cert with
        | none => exact lineSound valid
        | some proof => exact entryHull (entry := ⟨lhs, rhs, some last, id, proof.1, proof.2⟩) valid
      · exact ih more later

end P100.Exact
