import VerifiedTalmud.Catalog

namespace Talmud.OverseasGift
open Catalog
set_option autoImplicit false

def included (o d : Prop) := (o ∧ ¬d)

theorem change (o d : Prop) : (included o d ∧ ¬included d o) ↔ o ∧ ¬d := by
  unfold included at *
  grind

theorem exclusive (o d : Prop) (x : o ∨ d) (y : ¬(o ∧ d)) : (included o d ↔ ¬d) ∧ (¬included o d ↔ d) := by
  unfold included at *
  grind

end Talmud.OverseasGift
