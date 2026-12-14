import VerifiedTalmud.Catalog

namespace Talmud.StewardOathTime
open Catalog
set_option autoImplicit false

def charge (p : Person) (s n : Prop) := p=«rav-ashi» ∧ (s ∧ n)

theorem separate (s n : Prop) : (charge «rav-ashi» s n ∧ ¬charge «rav-ashi» s (¬n)) ↔ s ∧ n := by
  unfold charge at *
  grind

theorem discrimination (s n : Prop) (x : ¬charge «rav-ashi» s n) : (charge «rav-ashi» True n ↔ ¬s ∧ n) ∧ (charge «rav-ashi» s True ↔ s ∧ ¬n) := by
  unfold charge at *
  grind

end Talmud.StewardOathTime
