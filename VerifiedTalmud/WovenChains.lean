import VerifiedTalmud.Catalog

namespace Talmud.WovenChains
open Catalog
set_option autoImplicit false

def reason (p : Person) (w d : Prop) := p=«rav» ∧ w ∨ p=«rav-huna-b-r-yehoshua» ∧ ¬d

theorem split (w d : Prop) : reason «rav» w d ∧ ¬reason «rav-huna-b-r-yehoshua» w d ↔ w ∧ d := by
  have distinct : «rav» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold reason at *
  grind

theorem shared (w d : Prop) : reason «rav» w d ∧ reason «rav-huna-b-r-yehoshua» w d ↔ w ∧ ¬d := by
  have distinct : «rav» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold reason at *
  grind

end Talmud.WovenChains
