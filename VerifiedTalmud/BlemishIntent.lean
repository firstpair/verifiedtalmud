import VerifiedTalmud.Catalog

namespace Talmud.BlemishIntent
open Catalog
set_option autoImplicit false

def reading (p : Person) (i r a : Prop) := p=«shimon-bar-yochai» ∧ ((r ∨ ¬a) → i)

theorem restriction (i r : Prop) (h : reading «shimon-bar-yochai» i r False) : reading «shimon-bar-yochai» i r True ∧ (r → i) := by
  unfold reading at *
  grind

theorem disagreement (i r : Prop) : (reading «shimon-bar-yochai» i r True ∧ ¬reading «shimon-bar-yochai» i r False) ↔ ¬r ∧ ¬i := by
  unfold reading at *
  grind

end Talmud.BlemishIntent
