import VerifiedTalmud.Catalog

namespace Talmud.CherubReadings
open Catalog
set_option autoImplicit false

def contrast (p : Person) (l i s : Prop) := p=«rabbi-abahu» ∧ ((s → i) ∧ l)

theorem counter (l i s : Prop) (x : contrast «rabbi-abahu» l i s) (a : s) : ¬(l → ¬i) ∧ ¬(l → ¬s) := by
  unfold contrast at *
  grind

theorem difference : contrast «rabbi-abahu» True True False ∧ contrast «rabbi-abahu» True True True := by
  unfold contrast at *
  grind

end Talmud.CherubReadings
