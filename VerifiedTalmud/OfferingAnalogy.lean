import VerifiedTalmud.Catalog

namespace Talmud.OfferingAnalogy
open Catalog
set_option autoImplicit false

def reading (p : Person) (s v : Prop) := p=«rav-nachman-b-yaakov» ∧ (v ↔ ¬s)

theorem difference (s t : Prop) (a : reading «rav-nachman-b-yaakov» s True) (b : reading «rav-nachman-b-yaakov» t False) : ¬s ∧ t ∧ ¬(s ↔ t) := by
  unfold reading at *
  grind

theorem obligation (s v : Prop) (h : reading «rav-nachman-b-yaakov» s v) (o : Prop) (x : v) : ¬s ∧ ((v → o) ↔ o) := by
  unfold reading at *
  grind

end Talmud.OfferingAnalogy
