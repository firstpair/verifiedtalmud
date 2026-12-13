import VerifiedTalmud.Catalog

namespace Talmud.CarryingStraps
open Catalog
set_option autoImplicit false

def carried (p : Person) (i t : Prop) := (p=«rav-hama-b-gurya» ∨ p=«rav») ∧ (i ↔ ¬t)

theorem contrast (x y : Prop) (h : carried «rav-hama-b-gurya» False x) (k : carried «rav» True y) : ¬(x ↔ y) ∧ (y → x) := by
  have distinct : «rav-hama-b-gurya» ≠ «rav» := by decide
  unfold carried at *
  grind

theorem recover (i j x y : Prop) (a : carried «rav» i x) (b : carried «rav-hama-b-gurya» j y) : (i ↔ j) ↔ (x ↔ y) := by
  have distinct : «rav-hama-b-gurya» ≠ «rav» := by decide
  unfold carried at *
  grind

end Talmud.CarryingStraps
