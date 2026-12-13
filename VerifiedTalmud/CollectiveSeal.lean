import VerifiedTalmud.Catalog

namespace Talmud.CollectiveSeal
open Catalog
set_option autoImplicit false

def available (p : Person) (c t : Prop) := p=«rav» ∧ (c ∨ t)

theorem scope (t : Prop) : (available «rav» True t ∧ ¬ available «rav» False t) ↔ ¬t := by
  unfold available at *
  grind

theorem constant (c : Prop) : (available «rav» c True ∧ available «rav» c False) ↔ c := by
  unfold available at *
  grind

end Talmud.CollectiveSeal
