import VerifiedTalmud.Catalog

namespace Talmud.IntentPrecedents
open Catalog
set_option autoImplicit false

def compatible (p : Person) (i c g a : Prop) := p=«rava» ∧ ((i → g) ∧ (c → a))

theorem joint (i c : Prop) : (compatible «rava» i c True False ∧ compatible «rava» i c False True ↔ ¬i ∧ ¬c) := by
  unfold compatible at *
  grind

theorem oneAlone : (compatible «rava» True False True False ∧ ¬compatible «rava» True False False True) ∧ (compatible «rava» False True False True ∧ ¬compatible «rava» False True True False) := by
  unfold compatible at *
  grind

end Talmud.IntentPrecedents
