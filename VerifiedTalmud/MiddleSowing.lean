import VerifiedTalmud.Catalog

namespace Talmud.MiddleSowing
open Catalog
set_option autoImplicit false

def assignment (p : Person) (h s d : Prop) := p=«rabbi-chiyya-b-abba» ∧ ((h ↔ ¬s) ∧ (d → ¬h))

theorem resolve (h s : Prop) (x : assignment «rabbi-chiyya-b-abba» h s True) : s ∧ ¬h := by
  unfold assignment at *
  grind

theorem dependence (d : Prop) : (assignment «rabbi-chiyya-b-abba» True False d ∧ assignment «rabbi-chiyya-b-abba» False True d) ↔ ¬d := by
  unfold assignment at *
  grind

end Talmud.MiddleSowing
