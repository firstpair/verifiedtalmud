import VerifiedTalmud.Catalog

namespace Talmud.GateIrreverence
open Catalog
set_option autoImplicit false

def scope (p : Person) (i v f t : Prop) := i ∧ v ∧ (p=«rav» ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬f ∧ t)

theorem gap (i v f t : Prop) : (scope «rav» i v f t ∧ ¬scope «rabbi-yochanan-b-napacha» i v f t) ↔ i ∧ v ∧ (f ∨ ¬t) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

theorem both (i v f t : Prop) : (scope «rabbi-yochanan-b-napacha» i v f t ∨ scope «rav» i v f t) ↔ i ∧ v := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

end Talmud.GateIrreverence
