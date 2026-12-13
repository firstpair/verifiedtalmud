import VerifiedTalmud.Catalog

namespace Talmud.CourtyardHeaps
open Catalog
set_option autoImplicit false

def justified (p : Person) (r h c : Prop) := p=«shimon-bar-yochai» ∧ (r ∧ (¬h ∨ c))

theorem dispute (r h c : Prop) : (justified «shimon-bar-yochai» r h c ∧ ¬(r ∧ ¬h)) ↔ r ∧ h ∧ c := by
  unfold justified at *
  grind

theorem noSign (r h : Prop) : (justified «shimon-bar-yochai» r h True ∧ ¬ justified «shimon-bar-yochai» r h False) ↔ r ∧ h := by
  unfold justified at *
  grind

end Talmud.CourtyardHeaps
