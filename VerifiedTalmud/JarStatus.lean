import VerifiedTalmud.Catalog

namespace Talmud.JarStatus
open Catalog
set_option autoImplicit false

def jugs (p : Person) (w j a b : Prop) := p=«rabbi-yaakov-b-acha» ∧ ((w ↔ j) ∧ (j ↔ a) ∧ b ∧ ¬w)

theorem second (w j a b : Prop) (x : jugs «rabbi-yaakov-b-acha» w j a b) : ¬a ∧ ¬(a ↔ b) ∧ ¬j := by
  unfold jugs at *
  grind

theorem iteration (w j a b : Prop) (x : jugs «rabbi-yaakov-b-acha» w j a b) : ¬jugs «rabbi-yaakov-b-acha» a b w j ∧ (w ↔ a) := by
  unfold jugs at *
  grind

end Talmud.JarStatus
