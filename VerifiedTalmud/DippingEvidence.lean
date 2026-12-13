import VerifiedTalmud.Catalog

namespace Talmud.DippingEvidence
open Catalog
set_option autoImplicit false

def reasons (p : Person) (i c m : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((i ∨ c) ∧ (m → ¬(c ∧ ¬i)))

theorem wording (i c m : Prop) (x : reasons «rabbi-yose-b-chalafta» i c m) (a : m) : i ∧ (c → i) := by
  unfold reasons at *
  grind

theorem alternative (c m : Prop) : reasons «rabbi-yose-b-chalafta» False c m ↔ c ∧ ¬m := by
  unfold reasons at *
  grind

end Talmud.DippingEvidence
