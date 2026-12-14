import VerifiedTalmud.Catalog

namespace Talmud.AlleywayObjection
open Catalog
set_option autoImplicit false

def reasoning (m a r : Prop) := ((m → a) ∧ (a ∧ ¬r → False))

theorem resolve (m a r : Prop) (x : reasoning m a r) (y : m) : a ∧ r := by
  unfold reasoning at *
  grind

theorem scope : reasoning True True True ∧ ¬reasoning True True False ∧ reasoning False False True := by
  unfold reasoning at *
  grind

end Talmud.AlleywayObjection
