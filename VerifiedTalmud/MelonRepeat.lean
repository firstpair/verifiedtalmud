import VerifiedTalmud.Catalog

namespace Talmud.MelonRepeat
open Catalog
set_option autoImplicit false

def discovery (p : Person) (h v r : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((h → v ∧ r) ∧ (¬h → ¬r))

theorem separate (h v r : Prop) (x : discovery «rabbi-yehoshua-b-levi» h v r) : (r ↔ h) ∧ (r → v) := by
  unfold discovery at *
  grind

theorem notEnough : discovery «rabbi-yehoshua-b-levi» True True True ∧ discovery «rabbi-yehoshua-b-levi» False True False ∧ ¬discovery «rabbi-yehoshua-b-levi» True False True := by
  unfold discovery at *
  grind

end Talmud.MelonRepeat
