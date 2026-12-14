import VerifiedTalmud.Catalog

namespace Talmud.FestivalAndReburial
open Catalog
set_option autoImplicit false

def reading (p : Person) (m f j a : Prop) := p=«abaye» ∧ ((m → ¬j) ∧ (a → j ∨ f))

theorem reconcile (m f j a : Prop) (x : reading «abaye» m f j a) (y : m) (z : a) : f ∧ ¬j := by
  unfold reading at *
  grind

theorem contrast : reading «abaye» True True False True ∧ ¬reading «abaye» True False False True ∧ reading «abaye» True True False False := by
  unfold reading at *
  grind

end Talmud.FestivalAndReburial
