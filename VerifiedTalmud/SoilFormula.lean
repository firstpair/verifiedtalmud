import VerifiedTalmud.Catalog

namespace Talmud.SoilFormula
open Catalog
set_option autoImplicit false

def valid (p : Person) (tree formulaTree : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (formulaTree → tree)

theorem twoFruits (a b f : Prop) : valid «rabbi-yehudah-b-ilai» a f ∧ valid «rabbi-yehudah-b-ilai» b f ↔ valid «rabbi-yehudah-b-ilai» (a ∧ b) f := by
  unfold valid at *
  grind

theorem reversal (a b : Prop) : (valid «rabbi-yehudah-b-ilai» a b ∧ ¬valid «rabbi-yehudah-b-ilai» b a) ↔ a ∧ ¬b := by
  unfold valid at *
  grind

end Talmud.SoilFormula
