import VerifiedTalmud.Catalog

namespace Talmud.BoardCourtyards
open Catalog
set_option autoImplicit false

def permit (p : Person) (t e b : Prop) := (p=«rav-huna» ∧ t ∧ ¬b) ∨ (p=«rava» ∧ (b ↔ ¬t ∨ e))

theorem agreement (t e b c : Prop) (h : permit «rav-huna» t e b) (k : permit «rava» t e c) : (b ↔ c) ↔ ¬e := by
  have distinct : «rav-huna» ≠ «rava» := by decide
  unfold permit at *
  grind

theorem single (b c : Prop) (x : permit «rava» True True b) (y : permit «rava» False False c) : (b ↔ c) ∧ ¬permit «rav-huna» True True c := by
  have distinct : «rav-huna» ≠ «rava» := by decide
  unfold permit at *
  grind

end Talmud.BoardCourtyards
