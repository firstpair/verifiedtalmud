import VerifiedTalmud.Catalog

namespace Talmud.LocationIdentifier
open Catalog
set_option autoImplicit false

def announce (p : Person) (h r a : Prop) := p=«rava» ∧ (a ↔ h ∨ ¬r)

theorem move (h a b : Prop) (x : announce «rava» h False a) (y : announce «rava» h True b) : (¬(a ↔ b) ↔ ¬h) ∧ (b → a) := by
  unfold announce at *
  grind

theorem diagnose (h r a : Prop) (x : announce «rava» h r a) (y : ¬a) : ¬h ∧ r ∧ announce «rava» True r True := by
  unfold announce at *
  grind

end Talmud.LocationIdentifier
