import VerifiedTalmud.Catalog

namespace Talmud.StackedRoof
open Catalog
set_option autoImplicit false

/- Compare possible meanings of Judah's condition for the lower sukkah. -/
def lower (p : Person) (criterion : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ ¬criterion

theorem separating (occupied fit : Prop) (physical : occupied → fit) :
    ¬(lower «rabbi-yehudah-b-ilai» occupied ↔ lower «rabbi-yehudah-b-ilai» fit) ↔
    fit ∧ ¬occupied := by
  unfold lower
  grind

theorem even_lower (occupied fit : Prop) (upper : fit)
    (h : lower «rabbi-yehudah-b-ilai» occupied) :
    ¬lower «rabbi-yehudah-b-ilai» fit ∧ ¬occupied := by
  unfold lower at *
  grind

theorem indistinguishable_endpoints :
    ∀ occupied fit : Prop, (occupied ↔ fit) →
    (lower «rabbi-yehudah-b-ilai» occupied ↔ lower «rabbi-yehudah-b-ilai» fit) := by
  unfold lower
  grind

end Talmud.StackedRoof
