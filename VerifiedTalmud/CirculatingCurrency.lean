import VerifiedTalmud.Catalog

namespace Talmud.CirculatingCurrency
open Catalog
set_option autoImplicit false

def currency (p : Person) (j c : Prop) := p=«rabbi-abun-jerusalem» ∧ (j ∨ c)

theorem gain (c : Prop) : (currency «rabbi-abun-jerusalem» True c ∧ ¬ currency «rabbi-abun-jerusalem» False c) ↔ ¬c := by
  unfold currency at *
  grind

theorem roads (c r : Prop) (a : ¬c) : (currency «rabbi-abun-jerusalem» True c ∧ r ↔ r) ∧ ¬(currency «rabbi-abun-jerusalem» False c ∧ r) := by
  unfold currency at *
  grind

end Talmud.CirculatingCurrency
