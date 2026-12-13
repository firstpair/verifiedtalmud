import VerifiedTalmud.Catalog

namespace Talmud.FallingJug
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 3:2:1–2.
MODELING: Fix Judah’s nonintentional case and separate the timing question from the later dispute over the object of intent. Treat the fall as a single tick and consider only at or after it. -/

def dispute (p : Person) (fall event : Nat) :=
  fall = event ∨ (p = «rabbi-yochanan-b-napacha» ∧ fall < event)

theorem gap (f t : Nat) :
    (dispute «rabbi-yochanan-b-napacha» f t ∧ ¬dispute «rabbi-elazar-b-pedat» f t)
      ↔ f < t := by
  have h : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold dispute
  grind

theorem persists (f t k : Nat) (h : dispute «rabbi-yochanan-b-napacha» f t) :
    dispute «rabbi-yochanan-b-napacha» f (t+k) := by
  unfold dispute at *
  grind

theorem duration (f n : Nat) :
    (∀ k ≤ n, dispute «rabbi-elazar-b-pedat» f (f+k) ↔
      dispute «rabbi-yochanan-b-napacha» f (f+k)) ↔ n = 0 := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  constructor
  · intro h
    have := h n (Nat.le_refl _)
    unfold dispute at this
    grind
  · rintro rfl k hk
    unfold dispute
    grind

end Talmud.FallingJug
