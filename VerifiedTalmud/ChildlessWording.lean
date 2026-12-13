import VerifiedTalmud.Catalog

namespace Talmud.ChildlessWording
open Catalog
set_option autoImplicit false

def history (p : Person) (d u b : Prop) := p=«rabbi-yudan» ∧ ((d → b ∧ u) ∧ (¬d → ¬b))

theorem past (d u b : Prop) (h : history «rabbi-yudan» d u b) (k : b) : d ∧ u := by
  unfold history at *
  grind

theorem exclusion (d b : Prop) (h : history «rabbi-yudan» d False b) : ¬d ∧ ¬b := by
  unfold history at *
  grind

end Talmud.ChildlessWording
