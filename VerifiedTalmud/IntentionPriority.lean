import VerifiedTalmud.Catalog

namespace Talmud.IntentionPriority
open Catalog
set_option autoImplicit false

def priority (p : Person) (s e f : Nat) := p=«rava» ∧ (s<e ∧ e<f)

theorem contrast (s e f : Nat) (x : priority «rava» s e f) : e<f ∧ ¬e<s ∧ s+2≤f := by
  unfold priority at *
  grind

theorem shift (s e f k : Nat) (x : priority «rava» s e f) : priority «rava» s (e+k) f ↔ k<f-e := by
  unfold priority at *
  grind

end Talmud.IntentionPriority
