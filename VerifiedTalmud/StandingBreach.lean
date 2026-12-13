import VerifiedTalmud.Catalog

namespace Talmud.StandingBreach
open Catalog
set_option autoImplicit false

def accepted (p : Person) (w g : Nat) := (p=«rav-pappa» ∧ g≤w) ∨ (p=«rav-huna-b-r-yehoshua» ∧ g<w)

theorem gap (w g : Nat) : (accepted «rav-pappa» w g ∧ ¬accepted «rav-huna-b-r-yehoshua» w g) ↔ w=g := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold accepted at *
  grind

theorem close (w g d : Nat) (h : accepted «rav-pappa» w g) (k : ¬accepted «rav-huna-b-r-yehoshua» w g) (x : d≤g) : accepted «rav-huna-b-r-yehoshua» (w+d) (g-d) ↔ 0<d := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold accepted at *
  grind

end Talmud.StandingBreach
