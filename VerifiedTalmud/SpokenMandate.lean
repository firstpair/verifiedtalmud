import VerifiedTalmud.Catalog

namespace Talmud.SpokenMandate
open Catalog
set_option autoImplicit false

def revocation (p : Person) (a w : Prop) := a ∨ p=«rabbi-yochanan-b-napacha» ∧ w

theorem gap (a w : Prop) : (revocation «rabbi-yochanan-b-napacha» a w ∧ ¬revocation «rabbi-shimon-b-lakish» a w) ↔ w ∧ ¬a := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold revocation at *
  grind

theorem objection (a w : Prop) (h : revocation «rabbi-shimon-b-lakish» a w) : a ∧ revocation «rabbi-yochanan-b-napacha» a False := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold revocation at *
  grind

end Talmud.SpokenMandate
