import VerifiedTalmud.Catalog

namespace Talmud.RighteousAndGood
open Catalog
set_option autoImplicit false

def distinction (p : Person) (h g r w : Prop) := p=«rava» ∧ ((r ↔ h ∧ g) ∧ (w ↔ ¬h ∧ ¬g))

theorem mixed (h g r w : Prop) (x : distinction «rava» h g r w) : (¬r ∧ ¬w ↔ h≠g) := by
  unfold distinction at *
  grind

theorem opposites (h g r w : Prop) (x : distinction «rava» h g r w) : ¬(r ∧ w) ∧ ((r ∨ w) ↔ (h ↔ g)) := by
  unfold distinction at *
  grind

end Talmud.RighteousAndGood
