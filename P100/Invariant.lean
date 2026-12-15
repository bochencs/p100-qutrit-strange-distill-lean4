module
public import P100.Actions
public import P100.Check

@[expose] public noncomputable section
namespace P100.Exact

def liftRow (row : Row) : Coordinates := fun pos => row pos

inductive Hull : Coordinates → Prop
  | base (idx : Id) : Hull (liftRow (ray idx))
  | add {left right} : Hull left → Hull right → Hull (left + right)
  | scale {vec} (weight : ℝ) : 0 ≤ weight → Hull vec → Hull (weight • vec)

theorem zeroHull : Hull 0 := by
  simpa using Hull.scale 0 le_rfl (.base 0)

theorem rayHull (idx : ℕ) : Hull (liftRow (ray idx)) := by
  by_cases small : idx < 633
  · exact .base ⟨idx, small⟩
  rw [saturate idx (by omega)]
  exact .base 632

theorem expandHull (terms : List (ℕ × ℕ)) : Hull (liftRow (expand terms)) := by
  induction terms with
  | nil => convert zeroHull using 1; funext pos; simp [liftRow, expand]
  | cons pair rest ih =>
    obtain ⟨idx, weight⟩ := pair
    convert Hull.add (Hull.scale weight (by positivity) (rayHull idx)) ih using 1
    ext pos
    simp [liftRow, expand]

theorem entryHull {entry : Entry} (valid : entry.check = true) :
    Hull (liftRow (entry.output ∘ entry.perm)) := by
  obtain ⟨positive, identity⟩ := of_decide_eq_true valid
  have eq : liftRow (expand entry.terms) =
      (entry.scale : ℝ) • liftRow (entry.output ∘ entry.perm) := by
    funext pos
    simp only [liftRow, Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← identity]
    push_cast
    rfl
  have inside := expandHull entry.terms
  rw [eq] at inside
  have cancel := Hull.scale (entry.scale : ℝ)⁻¹ (by positivity) inside
  rwa [inv_smul_smul₀ (by positivity : (entry.scale : ℝ) ≠ 0)] at cancel

theorem extend {operation : Coordinates → Coordinates}
    (add : ∀ left right, operation (left + right) = operation left + operation right)
    (scale : ∀ (weight : ℝ) vec, operation (weight • vec) = weight • operation vec)
    (onRays : ∀ idx : Id, Hull (operation (liftRow (ray idx))))
    {vec} (inside : Hull vec) : Hull (operation vec) := by
  induction inside with
  | base idx => exact onRays idx
  | add _ _ first second => rw [add]; exact .add first second
  | scale weight nonneg _ ih => rw [scale]; exact .scale weight nonneg ih

theorem moveHull (gen : Fin 4) {vec} (inside : Hull vec) : Hull (vec ∘ move gen) := by
  apply extend (operation := fun row => row ∘ move gen) (fun _ _ => rfl) (fun _ _ => rfl) _ inside
  intro idx
  convert Hull.base (redirect gen idx) using 1
  funext pos
  simp only [liftRow, Function.comp_apply, action]

theorem hullBound {vec} (inside : Hull vec) (pos : Fin 9) :
    -(∑ key, vec key) ≤ 6 * vec pos := by
  induction inside with
  | base idx => unfold liftRow; exact_mod_cast bounds idx pos
  | add _ _ first second => simp only [Pi.add_apply, Finset.sum_add_distrib]; linarith
  | scale weight nonneg _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left ih nonneg]

def uniform : Coordinates := fun _ => 1 / 9

theorem uniformHull : Hull uniform := by
  have rows : ray 73 + ray 74 + ray 84 = fun _ => 1 := by
    funext pos
    exact (by decide +kernel : ∀ key : Fin 9, ray 73 key + ray 74 key + ray 84 key = 1) pos
  convert Hull.scale (1 / 9) (by norm_num) (.add (.add (rayHull 73) (rayHull 74)) (rayHull 84)) using 1
  funext pos
  have eq := congrFun rows pos
  simp only [Pi.add_apply] at eq
  simp only [uniform, liftRow, Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← Int.cast_add, eq,
    Int.cast_one, mul_one]

def input (noise : ℝ) : Coordinates := fun pos =>
  (1 - noise) * (if pos = 0 then -(1 / 3) else 1 / 6) + noise / 9

theorem inputHull {noise : ℝ} (range : noise ∈ Set.Icc (3 / 8 : ℝ) 1) : Hull (input noise) := by
  obtain ⟨lower, upper⟩ := range
  have values : ∀ pos : Fin 9, ray 60 pos = if pos = 0 then -8 else 7 := by decide +kernel
  convert Hull.add (Hull.scale ((1 - noise) / 30) (by linarith) (rayHull 60))
    (Hull.scale ((8 * noise - 3) / 5) (by linarith) uniformHull) using 1
  funext pos
  simp only [input, uniform, liftRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, values]
  split <;> push_cast <;> ring

end P100.Exact
