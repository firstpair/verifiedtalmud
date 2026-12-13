import VerifiedTalmud.Catalog

namespace Talmud.ConfidenceLimit
open Catalog
set_option autoImplicit false

def confidence (o a d : Nat) := (o≤a ∧ a<d)

theorem counter (o a d : Nat) (h : confidence o a d) : o<d ∧ ¬(o≤a → d≤a) := by
  unfold confidence at *
  grind

theorem delay (o a d k : Nat) (h : confidence o a d) : (confidence o (a+k) d ↔ k<d-a) := by
  unfold confidence at *
  grind

end Talmud.ConfidenceLimit
