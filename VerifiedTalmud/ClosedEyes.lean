import VerifiedTalmud.Catalog

namespace Talmud.ClosedEyes
open Catalog
set_option autoImplicit false

def ground (f e : Prop) := (f ∨ ¬e)

theorem weekday (f e : Prop) : (ground f e ∧ ¬f) ↔ ¬f ∧ ¬e := by
  unfold ground at *
  grind

theorem date (e : Prop) : (ground True e ↔ ground False e) ↔ ¬e := by
  unfold ground at *
  grind

end Talmud.ClosedEyes
