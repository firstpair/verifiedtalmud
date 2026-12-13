import VerifiedTalmud.Catalog

namespace Talmud.LevirateReadings
open Catalog
set_option autoImplicit false

def acquisition (e g v : Prop) := ((e ∨ g) ∧ (e → v) ∧ (g → v))

theorem cases (e g v : Prop) (h : acquisition e g v) : v ∧ (¬e → g) := by
  unfold acquisition at *
  grind

theorem distinction (e g : Prop) (x : acquisition e g e) (y : acquisition e g g) : e ∧ g := by
  unfold acquisition at *
  grind

end Talmud.LevirateReadings
