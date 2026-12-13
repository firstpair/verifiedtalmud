import VerifiedTalmud.Catalog

namespace Talmud.AdultIntention
open Catalog
set_option autoImplicit false

def comparison (p : Person) (a r : Prop) := p=«rabbi-meir» ∧ a ∧ r

theorem scope (a r : Prop) : a ∧ ¬comparison «rabbi-meir» a r ↔ a ∧ ¬r := by
  unfold comparison at *
  grind

theorem limit (a r : Prop) (h : comparison «rabbi-meir» a r) : r ∧ ¬comparison «rabbi-meir» a False ∧ ¬comparison «rabbi-meir» False r := by
  unfold comparison at *
  grind

end Talmud.AdultIntention
