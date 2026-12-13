import VerifiedTalmud.Catalog

namespace Talmud.FifthPickup
open Catalog
set_option autoImplicit false

def forgotten (p : Person) (s t w : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ ((s ∧ t) ∨ (¬s ∧ w))

theorem delay (t w : Prop) : (forgotten «rebbi-abun-b-rebbi-hiyya» False t w ∧ ¬forgotten «rebbi-abun-b-rebbi-hiyya» True t w) ↔ w ∧ ¬t := by
  unfold forgotten at *
  grind

theorem agreement (t w : Prop) : (forgotten «rebbi-abun-b-rebbi-hiyya» False t w ↔ forgotten «rebbi-abun-b-rebbi-hiyya» True t w) ↔ (t ↔ w) := by
  unfold forgotten at *
  grind

end Talmud.FifthPickup
