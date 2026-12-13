import VerifiedTalmud.Catalog

namespace Talmud.AmramObjection
open Catalog
set_option autoImplicit false

def test (p : Person) (a r k : Prop) := p=«rebbi-simeon-b-rebbi-ayvo» ∧ ((a ∧ r → ¬k))

theorem cost (a r : Prop) : ¬test «rebbi-simeon-b-rebbi-ayvo» a r True ↔ a ∧ r := by
  unfold test at *
  grind

theorem alternatives : test «rebbi-simeon-b-rebbi-ayvo» False True True ∧ test «rebbi-simeon-b-rebbi-ayvo» True False True := by
  unfold test at *
  grind

end Talmud.AmramObjection
