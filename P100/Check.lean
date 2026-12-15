module
public import P100.Rays
@[expose] public section
namespace P100.Exact

def binary (left right : Row) (pos : Fin 9) : ℤ :=
  let base := pos.val / 3 * 3
  left (Fin.ofNat 9 base) * right pos +
  left (Fin.ofNat 9 (base + 1)) * right (Fin.ofNat 9 (base + (pos.val + 2) % 3)) +
  left (Fin.ofNat 9 (base + 2)) * right (Fin.ofNat 9 (base + (pos.val + 1) % 3))

def subPoint (first second : Fin 9) : Fin 9 :=
  Fin.ofNat 9 (3 * ((first.val / 3 + 3 - second.val / 3) % 3) +
    (first.val + 9 - second.val) % 3)

def ternary (left right last : Row) (pos : Fin 9) : ℤ :=
  let term := fun point => left point * right (subPoint point pos) *
    last (subPoint (subPoint 0 point) pos)
  term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6 + term 7 + term 8

def expand : List (ℕ × ℕ) → Row
  | [] => fun _ => 0
  | (idx, weight) :: rest => fun pos => (weight : ℤ) * ray idx pos + expand rest pos

structure Entry where
  left : ℕ
  right : ℕ
  last : Option ℕ
  perm : Fin 9 → Fin 9
  scale : ℕ
  terms : List (ℕ × ℕ)

def Entry.output (entry : Entry) : Row :=
  match entry.last with
  | none => binary (ray entry.left) (ray entry.right)
  | some idx => ternary (ray entry.left) (ray entry.right) (ray idx)

def Entry.check (entry : Entry) : Bool :=
  decide (0 < entry.scale ∧ ∀ pos, (entry.scale : ℤ) * entry.output (entry.perm pos) =
    expand entry.terms pos)

end P100.Exact
