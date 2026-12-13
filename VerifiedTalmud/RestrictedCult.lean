import VerifiedTalmud.Catalog

namespace Talmud.RestrictedCult
open Catalog
set_option autoImplicit false

def scope (p : Person) (m d : Prop) := p=«rabbi-elazar-b-shimon» ∧ (m ∧ d)

theorem narrowing (m d : Prop) : (d ∧ ¬ scope «rabbi-elazar-b-shimon» m d) ↔ d ∧ ¬m := by
  unfold scope at *
  grind

theorem excluded (m d : Prop) : (¬ scope «rabbi-elazar-b-shimon» m d ∧ ¬ scope «rabbi-elazar-b-shimon» (¬m) d) ↔ ¬d := by
  unfold scope at *
  grind

end Talmud.RestrictedCult
