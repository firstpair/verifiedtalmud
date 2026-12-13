import VerifiedTalmud.Catalog

namespace Talmud.EarlierTheft
open Catalog
set_option autoImplicit false

def distinction (p : Person) (n r : Prop) := p=«rav-chisda» ∧ ¬n ∨ r

theorem both (n r : Prop) : distinction «rav-chisda» n r ∧ ¬(¬n ∧ r) ↔ (n ↔ r) := by
  unfold distinction at *
  grind

theorem fail (n r : Prop) : ¬distinction «rav-chisda» n r ↔ n ∧ ¬r := by
  unfold distinction at *
  grind

end Talmud.EarlierTheft
