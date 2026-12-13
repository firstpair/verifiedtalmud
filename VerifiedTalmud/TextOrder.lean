import VerifiedTalmud.Catalog

namespace Talmud.TextOrder
open Catalog
set_option autoImplicit false

def allowed (p : Person) (same earlier : Prop) :=
  p = «rav-pappa» ∧ (same → earlier)

theorem scope (s : Prop) : (allowed «rav-pappa» s True ∧ allowed «rav-pappa» s False) ↔ ¬s := by
  unfold allowed at *
  grind

theorem months (a b : Nat) (late : b < a) (s : Prop) (h : allowed «rav-pappa» s (a ≤ b)) :
    ¬s := by
  unfold allowed at *
  grind

end Talmud.TextOrder
