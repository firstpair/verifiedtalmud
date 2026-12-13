import VerifiedTalmud.Catalog

namespace Talmud.ScrollWraps
open Catalog
set_option autoImplicit false

def explains (p : Person) (holder warms : Prop) :=
  p=«rabbi-yonatan» ∧ holder ∨ p=«rav» ∧ warms

theorem split (x y : Prop) : (explains «rabbi-yonatan» x y ↔ explains «rav» x y) ↔ (x ↔ y) := by
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold explains at *
  grind

theorem witness (x y : Prop) (h : explains «rav» x y) : ¬explains «rabbi-yonatan» x y ↔ ¬x := by
  have distinct : «rabbi-yonatan» ≠ «rav» := by decide
  unfold explains at *
  grind

end Talmud.ScrollWraps
