module
public import P100.Product
public import P100.PairData
@[expose] public noncomputable section
namespace P100.Exact

theorem rowSound {lhs rhs : ℕ} {others : List ℕ} {certs : List Decomp}
    (pass : testRow lhs others certs = true) (mem : rhs ∈ others) :
    Hull (product (liftRow (ray lhs)) (liftRow (ray rhs))) := by
  induction others generalizing certs with
  | nil => simp at mem
  | cons head tail ih =>
    cases certs with
    | nil => simp [testRow] at pass
    | cons cert rest =>
      obtain ⟨valid, more⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp mem with rfl | later
      · have eq : liftRow (binary (ray lhs) (ray rhs)) =
            product (liftRow (ray lhs)) (liftRow (ray rhs)) := by
          funext pos
          simp [liftRow, binary, product]
        rw [← eq]
        exact entryHull (entry := ⟨lhs, rhs, none, id, cert.1, cert.2⟩) valid
      · exact ih more later

theorem Independent.comp {one two} (first : Independent one) (second : Independent two) :
    Independent (one ∘ two) := by
  refine ⟨fun {_} inside => second.1 (first.1 inside), ?_⟩
  intro left right
  change product ((left ∘ one) ∘ two) right = _
  rw [second.2, first.2]
  rfl

theorem Independent.repeatMap {perm} (good : Independent perm) (count : Fin 3) :
    Independent (times perm count) := by
  unfold times
  split
  · exact ⟨fun {_} inside => inside, fun _ _ => rfl⟩
  split
  · exact good
  exact good.comp good

theorem local_ok (slope offset) : Independent (localMap slope offset) :=
  (independent_skew.repeatMap slope).comp (independent_slide.repeatMap offset)

def Compatible (left : Coordinates) := ∀ {right}, Hull right → Hull (product left right)

theorem along {perm} (good : Joint perm) (inverse : perm ∘ perm ∘ perm ∘ perm ∘ perm ∘ perm = id)
    {left} (all : Compatible left) : Compatible (left ∘ perm) := by
  intro right inside
  have pre := good.1 (good.1 (good.1 (good.1 (good.1 inside))))
  have post := good.1 (all pre)
  rw [← good.2] at post
  change Hull (product (left ∘ perm) (right ∘ (perm ∘ perm ∘ perm ∘ perm ∘ perm ∘ perm))) at post
  rw [inverse] at post
  exact post

theorem joint_ok {left} (all : Compatible left) (rev shift) : Compatible (left ∘ jointMap rev shift) := by
  have rot : ∀ {vec}, Compatible vec → Compatible (vec ∘ move 0) :=
    fun {_} good => along joint_shift (by funext pos; revert pos; decide) good
  have first : Compatible (left ∘ times (move 0) shift) := by
    unfold times
    split
    · exact all
    split
    · exact rot all
    exact rot (rot all)
  unfold jointMap
  split
  · exact fun {_} inside => along joint_flip (by funext pos; revert pos; decide) first inside
  exact fun {_} inside => first inside

theorem compatibleRay (idx : Id) : Compatible (liftRow (ray idx)) := by
  obtain ⟨mem, eq⟩ := reduceFirst idx
  obtain ⟨cert, pass⟩ := allRows _ mem
  have first : Compatible (liftRow (ray (firstInfo idx).1)) := by
    intro right inside
    rw [product_comm]
    apply extend (operation := fun vec => product vec _) (fun _ _ => add_product _ _ _)
      (fun _ _ => scale_product _ _ _) _ inside
    intro other
    obtain ⟨included, same⟩ := reduceSecond other
    have good := local_ok (secondInfo other).2.1 (secondInfo other).2.2.1
    have result := rowSound pass included
    rw [product_comm] at result
    rw [funext same]
    have post := good.1 result
    rw [← good.2] at post
    exact post
  have good := local_ok (firstInfo idx).2.1 (firstInfo idx).2.2.1
  have better : Compatible (liftRow (ray (firstInfo idx).1) ∘
      localMap (firstInfo idx).2.1 (firstInfo idx).2.2.1) := by
    intro right inside
    rw [good.2]
    exact good.1 (first inside)
  rw [funext eq]
  exact fun {_} inside => joint_ok better (firstInfo idx).2.2.2.1 (firstInfo idx).2.2.2.2 inside

theorem binaryClosure {left right} (first : Hull left) (second : Hull right) :
    Hull (product left right) :=
  extend (operation := fun vec => product vec right) (fun _ _ => add_product _ _ _)
    (fun _ _ => scale_product _ _ _) (fun idx => compatibleRay idx second) first

end P100.Exact
