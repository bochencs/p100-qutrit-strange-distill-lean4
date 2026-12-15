module
public import P100.Orbit
import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace P100.Exact
set_option maxHeartbeats 4000000

def product (left right : Coordinates) (pos : Fin 9) : ℝ :=
  let base := pos.val / 3 * 3
  left (Fin.ofNat 9 base) * right pos +
  left (Fin.ofNat 9 (base + 1)) * right (Fin.ofNat 9 (base + (pos.val + 2) % 3)) +
  left (Fin.ofNat 9 (base + 2)) * right (Fin.ofNat 9 (base + (pos.val + 1) % 3))

theorem product_comm (left right : Coordinates) : product left right = product right left := by
  funext pos
  fin_cases pos <;> unfold product <;> ring!

theorem add_product (left right last : Coordinates) :
    product (left + right) last = product left last + product right last := by
  funext pos
  simp only [product, Pi.add_apply]
  ring

theorem scale_product (weight : ℝ) (left right : Coordinates) :
    product (weight • left) right = weight • product left right := by
  funext pos
  simp only [product, Pi.smul_apply, smul_eq_mul]
  ring

def Preserves (perm : Fin 9 → Fin 9) := ∀ {vec}, Hull vec → Hull (vec ∘ perm)

theorem slide_ok : Preserves slide := by
  have eq : slide = move 1 ∘ move 0 ∘ move 1 := by funext pos; exact
    (by decide : ∀ key, slide key = (move 1 ∘ move 0 ∘ move 1) key) pos
  rw [eq]
  exact fun {_} inside => moveHull 1 (moveHull 0 (moveHull 1 inside))

theorem flip_ok : Preserves flip := by
  have eq : flip = move 3 ∘ move 1 ∘ move 3 ∘ move 1 := by funext pos; exact
    (by decide : ∀ key, flip key = (move 3 ∘ move 1 ∘ move 3 ∘ move 1) key) pos
  rw [eq]
  exact fun {_} inside => moveHull 1 (moveHull 3 (moveHull 1 (moveHull 3 inside)))

def Independent (perm : Fin 9 → Fin 9) := Preserves perm ∧ ∀ left right,
    product (left ∘ perm) right = product left right ∘ perm

def Joint (perm : Fin 9 → Fin 9) := Preserves perm ∧ ∀ left right,
    product (left ∘ perm) (right ∘ perm) = product left right ∘ perm

theorem independent_slide : Independent slide := by
  refine ⟨slide_ok, ?_⟩
  intro left right
  funext pos
  fin_cases pos <;> simp only [Function.comp_apply, product] <;> ring!

theorem independent_skew : Independent (move 2) := by
  refine ⟨moveHull 2, ?_⟩
  intro left right
  funext pos
  fin_cases pos <;> simp only [Function.comp_apply, product] <;> ring!

theorem joint_flip : Joint flip := by
  refine ⟨flip_ok, ?_⟩
  intro left right
  funext pos
  fin_cases pos <;> simp only [Function.comp_apply, product] <;> ring!

theorem joint_shift : Joint (move 0) := by
  refine ⟨moveHull 0, ?_⟩
  intro left right
  funext pos
  fin_cases pos <;> rfl

end P100.Exact
