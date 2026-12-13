import VerifiedTalmud.Catalog
/-! Jerusalem Shekalim 3:2:1. Compare order and distinguishability
of the inscriptions, with punctuation as transmitted. -/
namespace Talmud.ChestOrder
open Catalog
def letters : List String := ["אל״ף", "בי״ת", "גימ״ל."]
def greek : List String := ["אלפ״א", "בית״א", "גמל״א."]


abbrev Position := Fin 3
def tag (p : Option Person) (i : Position) :=
  if p = some «rabbi-yishmael-b-elisha» then greek[i.val]? else letters[i.val]?

theorem unique (i j : Position) :
    (tag (some «rabbi-yishmael-b-elisha») i = tag (some «rabbi-yishmael-b-elisha») j ↔ i = j) ∧
    (tag none i = tag none j ↔ i = j) := by
  revert i j
  unfold tag; decide

theorem disjoint (i j : Position) :
    tag (some «rabbi-yishmael-b-elisha») i ≠ tag none j := by
  revert i j
  unfold tag; decide

-- The two label systems each identify a register entry by position.
def translate (p : Option Person) (x y : Option String) :=
  ∃ i, tag none i = x ∧ tag p i = y

theorem reversible (x y z : Option String)
    (h : translate (some «rabbi-yishmael-b-elisha») x z)
    (k : translate (some «rabbi-yishmael-b-elisha») y z) : x = y := by
  rcases h with ⟨i,rfl,h⟩
  rcases k with ⟨j,rfl,k⟩
  exact (unique i j).2.mpr ((unique i j).1.mp (h.trans k.symm))

-- 3:2:2 as transmitted: do not take the first before the second,
-- nor the second before the third. Compare a schedule of three
-- distinct times, indexed by the inscription on the basket.
def order (p : Option Person) (time : Option String → Nat) :=
  time (tag p 2) < time (tag p 1) ∧ time (tag p 1) < time (tag p 0)

theorem transport (a b : Option String → Nat)
    (h : ∀ x y, translate (some «rabbi-yishmael-b-elisha») x y → a x = b y) :
    order none a ↔ order (some «rabbi-yishmael-b-elisha») b := by
  unfold order
  rw [h _ _ ⟨2,rfl,rfl⟩,h _ _ ⟨1,rfl,rfl⟩,h _ _ ⟨0,rfl,rfl⟩]

theorem forced (t : Option String → Nat)
    (h : order (some «rabbi-yishmael-b-elisha») t)
    (k : t (tag (some «rabbi-yishmael-b-elisha») 0) < 3) :
    t (some "גמל״א.") = 0 ∧ t (some "בית״א") = 1 ∧ t (some "אלפ״א") = 2 := by
  change t (some "גמל״א.") < t (some "בית״א") ∧ t (some "בית״א") < t (some "אלפ״א") at h
  change t (some "אלפ״א") < 3 at k
  omega

theorem attainable : ∃ t, order (some «rabbi-yishmael-b-elisha») t ∧
    t (tag (some «rabbi-yishmael-b-elisha») 0) = 2 := by
  refine ⟨fun x => if x = some "גמל״א." then 0 else if x = some "בית״א" then 1 else 2,?_⟩
  unfold order tag; decide

def capacity (baskets seah : Nat) := seah = baskets * 3

theorem annual (rounds : Nat) : capacity (3*rounds) 27 ↔ rounds = 3 := by
  unfold capacity; omega

end Talmud.ChestOrder
