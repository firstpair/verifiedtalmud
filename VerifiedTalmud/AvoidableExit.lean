import VerifiedTalmud.Catalog

namespace Talmud.AvoidableExit
open Catalog
set_option autoImplicit false

def explain (p : Person) (compulsion ordinary : Prop) := (p=«rava» ∧ ¬compulsion ∧ ¬ordinary) ∨ (p=«abaye» ∧ compulsion)

theorem contrast (c o : Prop) : explain «abaye» c o ∧ ¬explain «rava» c o ↔ c := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold explain at *
  grind

theorem openCase (c o : Prop) (a : explain «abaye» c o) : explain «abaye» c (¬o) ∧ ¬explain «rava» c (¬o) := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold explain at *
  grind

end Talmud.AvoidableExit
