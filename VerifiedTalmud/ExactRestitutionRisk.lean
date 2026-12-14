import VerifiedTalmud.Catalog

namespace Talmud.ExactRestitutionRisk
open Catalog
set_option autoImplicit false

def objection (p : Person) (l r s m : Prop) := p=«abaye» ∧ ((l ∧ r → s) ∧ ¬s ∧ (l ∨ m))

theorem monetary (l r s m : Prop) (h : objection «abaye» l r s m) (k : r) : m ∧ ¬l := by
  unfold objection at *
  grind

theorem burden (l r s m : Prop) (h : objection «abaye» l r s m) (k : ¬m) : ¬r ∧ l := by
  unfold objection at *
  grind

end Talmud.ExactRestitutionRisk
