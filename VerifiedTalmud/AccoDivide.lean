import VerifiedTalmud.Catalog

namespace Talmud.AccoDivide
open Catalog
set_option autoImplicit false

def district (p : Person) (i o a b : Prop) := p=«rabbi-yaakov-b-acha» ∧ ((a → i) ∧ (¬a → o) ∧ (b → i) ∧ (¬b → o))

theorem crossing (i o : Prop) : (district «rabbi-yaakov-b-acha» i o True False ∧ district «rabbi-yaakov-b-acha» i o False True) ↔ i ∧ o := by
  unfold district at *
  grind

theorem destination (i o a b : Prop) : (district «rabbi-yaakov-b-acha» i o a b ∧ district «rabbi-yaakov-b-acha» i o a (¬b)) ↔ i ∧ o := by
  unfold district at *
  grind

end Talmud.AccoDivide
