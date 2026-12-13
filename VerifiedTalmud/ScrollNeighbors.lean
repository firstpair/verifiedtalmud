import VerifiedTalmud.Catalog

namespace Talmud.ScrollNeighbors
open Catalog
set_option autoImplicit false

/- Positive hits count restricted neighbors of two kinds of entry.
   Overlapping calendar days are counted once per entry. -/
def beforeAfter (p : Person) (e f before after : Nat) :=
  (p = «rabbi-meir» ∧ before = e ∧ after = 0) ∨
  (p = «rabbi-yose-b-chalafta» ∧ before = e+f ∧ after = e)

theorem difference (e f a b c d : Nat) (m : beforeAfter «rabbi-meir» e f a b)
    (y : beforeAfter «rabbi-yose-b-chalafta» e f c d) :
    c+d = a+b+e+f ∧ c = a+f ∧ d = b+e := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [beforeAfter,h,Ne.symm h] at m y
  omega

theorem decode (a b : Nat) :
    (∃ e f, beforeAfter «rabbi-yose-b-chalafta» e f a b) ↔ b ≤ a := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  have hn := Ne.symm h
  unfold beforeAfter
  simp only [hn, false_and, false_or, true_and, eq_self]
  constructor
  · rintro ⟨e,f,he⟩
    omega
  · intro hb
    exact ⟨b,a-b,by omega⟩

theorem blind_spot (e f g a b : Nat) :
    beforeAfter «rabbi-meir» e f a b ↔ beforeAfter «rabbi-meir» e g a b := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [beforeAfter,h]

end Talmud.ScrollNeighbors
