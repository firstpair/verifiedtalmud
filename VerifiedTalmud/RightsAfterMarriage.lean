import VerifiedTalmud.Catalog

namespace Talmud.RightsAfterMarriage
open Catalog
set_option autoImplicit false

def rights (p : Person) (h w : Nat) := p=«abaye» ∧ h=w ∨ p=«rava» ∧ h>w

theorem joint (h w : Nat) (x : rights «abaye» h w ∨ rights «rava» h w) : h≥w ∧ ¬(rights «abaye» h w ∧ rights «rava» h w) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold rights at *
  grind

theorem successor (h w : Nat) (y : h>0) : (h-1≥w ↔ rights «rava» h w) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold rights at *
  grind

end Talmud.RightsAfterMarriage
