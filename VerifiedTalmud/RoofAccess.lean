import VerifiedTalmud.Catalog

namespace Talmud.RoofAccess
open Catalog
set_option autoImplicit false

def roof (p : Person) (e h v : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ (v ↔ ¬e ∧ ¬h)) ∨ (p=«rav-zera» ∧ (v ↔ ¬h))

theorem difference (e h v : Prop) (x : roof «rav-zera» e h v) : (¬roof «rabbi-yochanan-b-napacha» e h v ↔ e ∧ ¬h) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  unfold roof at *
  grind

theorem invariant (h v : Prop) : (roof «rabbi-yochanan-b-napacha» True h v ∧ roof «rabbi-yochanan-b-napacha» False h v) ↔ h ∧ ¬v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  unfold roof at *
  grind

end Talmud.RoofAccess
