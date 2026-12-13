import VerifiedTalmud.Catalog

namespace Talmud.ClaimedImpurity
open Catalog
set_option autoImplicit false

def distinction (p : Person) (k e : Prop) := p=«rabbi-ila-jerusalem» ∧ ((k → ¬e) ∧ (¬k → e))

theorem pair (k u e f : Prop) (a : distinction «rabbi-ila-jerusalem» k e) (b : distinction «rabbi-ila-jerusalem» u f) : ((e ↔ f) ↔ (k ↔ u)) := by
  unfold distinction at *
  grind

theorem coexist (k e : Prop) (a : distinction «rabbi-ila-jerusalem» k e) : ¬ distinction «rabbi-ila-jerusalem» (¬k) e ∧ distinction «rabbi-ila-jerusalem» (¬k) (¬e) := by
  unfold distinction at *
  by_cases x : k <;> grind

end Talmud.ClaimedImpurity
