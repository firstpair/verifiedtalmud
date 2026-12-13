import VerifiedTalmud.Catalog

namespace Talmud.MistakenIdentity
open Catalog
set_option autoImplicit false

def regret (p : Person) (s i : Prop) := p=«rav-chiya-b-ashi» ∧ (s ∧ i)

theorem distinguish (s i : Prop) (x : regret «rav-chiya-b-ashi» s i) : ¬(i → ¬s) ∧ ¬(s → ¬i) := by
  unfold regret at *
  grind

theorem responses (s i : Prop) (x : regret «rav-chiya-b-ashi» s i) (r : Prop) : ((r ↔ ¬s) ∧ (r ↔ i)) ↔ False := by
  unfold regret at *
  grind

end Talmud.MistakenIdentity
