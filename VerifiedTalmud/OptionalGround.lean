import VerifiedTalmud.Catalog

namespace Talmud.OptionalGround
open Catalog
set_option autoImplicit false

def tests (p : Person) (a o l : Prop) := p=«abba-shaul» ∧ ((l → a) ∧ (l → o))

theorem independence (a o : Prop) : ¬tests «abba-shaul» a o True ↔ ¬a ∨ ¬o := by
  unfold tests at *
  grind

theorem scope (a o : Prop) : (tests «abba-shaul» a o True ∧ tests «abba-shaul» a o False) ↔ a ∧ o := by
  unfold tests at *
  grind

end Talmud.OptionalGround
