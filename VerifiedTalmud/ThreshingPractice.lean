import VerifiedTalmud.Catalog

namespace Talmud.ThreshingPractice
open Catalog
set_option autoImplicit false

def objection (p : Person) (r u : Prop) := p=«rabbi-yose-b-chalafta» ∧ (r ∧ ¬u)

theorem custom (r u : Prop) : (objection «rabbi-yose-b-chalafta» r False ∧ ¬ objection «rabbi-yose-b-chalafta» r u) ↔ r ∧ u := by
  unfold objection at *
  grind

theorem counter (r u : Prop) (x : u) (y : r) : ¬(r → objection «rabbi-yose-b-chalafta» r u) ∧ objection «rabbi-yose-b-chalafta» r False := by
  unfold objection at *
  grind

end Talmud.ThreshingPractice
