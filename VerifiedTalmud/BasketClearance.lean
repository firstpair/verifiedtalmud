import VerifiedTalmud.Catalog

namespace Talmud.BasketClearance
open Catalog
set_option autoImplicit false

def below (p : Person) (h u : Nat) := p=«rav» ∧ h<u

theorem raiseBy (h u d : Nat) (h₁ : below «rav» h u) : below «rav» (h+d) u ↔ d<u-h := by
  unfold below at *
  grind

theorem limit (h u : Nat) : (below «rav» h u ∧ ¬below «rav» (h+1) u) ↔ h+1=u := by
  unfold below at *
  grind

end Talmud.BasketClearance
