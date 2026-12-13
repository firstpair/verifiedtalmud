import VerifiedTalmud.Catalog

namespace Talmud.HalfBaseline
open Catalog
set_option autoImplicit false

def payment (p : Person) (t h b : Nat) := t=h+h ∧ (p=«rav-pappa» ∧ b=t ∨ p=«rav-huna-b-r-yehoshua» ∧ b=0)

theorem difference (t h b : Nat) (x : payment «rav-pappa» t h b) (y : 0<t) : payment «rav-huna-b-r-yehoshua» t h 0 ∧ h<b ∧ b-h=h := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold payment at *
  grind

theorem identify (t h b : Nat) (x : payment «rav-pappa» t h b) : payment «rav-huna-b-r-yehoshua» t h b ↔ t=0 := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold payment at *
  grind

end Talmud.HalfBaseline
