import VerifiedTalmud.Catalog

namespace Talmud.JointDivision
open Catalog
set_option autoImplicit false

def statuses (p : Person) (u m l a : Prop) := p=«rav» ∧ ((l ↔ m) ∧ (a ↔ m ∨ ¬u))

theorem mixed (u m l a : Prop) (x : statuses «rav» u m l a) : (a ∧ ¬l ↔ ¬u ∧ ¬m) ∧ (l → a) := by
  unfold statuses at *
  grind

theorem location (u m l a : Prop) (x : statuses «rav» u m l a) : (statuses «rav» (¬u) m l a ↔ m) := by
  unfold statuses at *
  grind

end Talmud.JointDivision
