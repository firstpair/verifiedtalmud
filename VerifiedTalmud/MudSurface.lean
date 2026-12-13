import VerifiedTalmud.Catalog

namespace Talmud.MudSurface
open Catalog
set_option autoImplicit false

def wipe (p : Person) (w g : Prop) := p=«rava» ∧ w ∧ ¬g ∨ p=«rav-pappa» ∧ w ∧ g

theorem separation (w g : Prop) : (wipe «rava» w g ∨ wipe «rav-pappa» w g) ↔ w := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold wipe at *
  grind

theorem identify (w g : Prop) (x : wipe «rava» w g ∨ wipe «rav-pappa» w g) : (g ↔ wipe «rav-pappa» w g) ∧ (¬g ↔ wipe «rava» w g) := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold wipe at *
  grind

end Talmud.MudSurface
