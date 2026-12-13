import VerifiedTalmud.Catalog

namespace Talmud.JubileeReading
open Catalog
set_option autoImplicit false

def term (p : Person) (e : Prop) (j y : Nat) := p=«rav-nahman-b-yitzhak» ∧ ((e ∧ 6<j ∧ y=j) ∨ (¬e ∧ y=6))

theorem seventh (e : Prop) (j y : Nat) (a : term «rav-nahman-b-yitzhak» e j y) : (y=7 ↔ e ∧ j=7) ∧ (y=6 ↔ ¬e) := by
  unfold term at *
  grind

theorem margin (j y : Nat) (a : term «rav-nahman-b-yitzhak» True j y) : 1≤y-6 ∧ (y-6=1 ↔ j=7) := by
  unfold term at *
  grind

end Talmud.JubileeReading
