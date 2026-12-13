import VerifiedTalmud.Catalog

namespace Talmud.BoatCompromise
open Catalog
set_option autoImplicit false

def priority (a b : Prop) := (a ∧ ¬b)

theorem asymmetric (a b : Prop) (h : priority a b) : ¬ priority b a ∧ ¬(a ↔ b) := by
  unfold priority at *
  grind

theorem tie (a b : Prop) : (¬ priority a b ∧ ¬ priority b a) ↔ (a ↔ b) := by
  unfold priority at *
  grind

end Talmud.BoatCompromise
