import VerifiedTalmud.Catalog

namespace Talmud.FastContrast
open Catalog
set_option autoImplicit false

def complete (p : Person) (s d a c : Prop) := p=«rav-ashi» ∧ (s ∧ d → a ∨ c)

theorem omission (s d a c : Prop) (x : complete «rav-ashi» s d a c) (a1 : d) (b : ¬a ∧ ¬c) : ¬s := by
  unfold complete at *
  grind

theorem publicCase (d : Prop) : (complete «rav-ashi» False d False False ∧ ¬complete «rav-ashi» True d False False) ↔ d := by
  unfold complete at *
  grind

end Talmud.FastContrast
