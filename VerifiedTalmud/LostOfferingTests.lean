import VerifiedTalmud.Catalog

namespace Talmud.LostOfferingTests
open Catalog
set_option autoImplicit false

def challenge (p : Person) (w a : Prop) := p=«rava» ∧ (¬w ∨ ¬a)

theorem independent (w a : Prop) : challenge «rava» True a ∧ challenge «rava» w True ↔ ¬a ∧ ¬w := by
  unfold challenge at *
  grind

theorem repair (w a : Prop) (h : challenge «rava» w a) : ¬challenge «rava» True a ↔ a ∧ ¬w := by
  unfold challenge at *
  grind

end Talmud.LostOfferingTests
