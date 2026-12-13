import VerifiedTalmud.Catalog

namespace Talmud.CrackSealing
open Catalog
set_option autoImplicit false

def pair (p : Person) (x y : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-elazar-b-pedat») ∧ (x ↔ ¬y)

theorem symmetric (x y : Prop) (a : pair «rabbi-yochanan-b-napacha» x y) : pair «rabbi-elazar-b-pedat» y x ∧ ¬pair «rabbi-elazar-b-pedat» x x := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold pair at *
  grind

theorem theory (x y : Prop) (a : pair «rabbi-elazar-b-pedat» x y) (i j : Prop) (u : x ↔ ¬i) (v : y ↔ ¬j) : ¬(i ↔ j) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold pair at *
  grind

end Talmud.CrackSealing
