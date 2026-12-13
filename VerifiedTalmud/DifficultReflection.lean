import VerifiedTalmud.Catalog

namespace Talmud.DifficultReflection
open Catalog
set_option autoImplicit false

def report (p : Person) (o t r : Prop) := p=«rabbi-elazar-b-shimon» ∧ (o ∧ t ∧ (r → ¬t))

theorem scope (o t r : Prop) (x : report «rabbi-elazar-b-shimon» o t r) : ¬r ∧ ¬(o → ¬t) := by
  unfold report at *
  grind

theorem norm (n : Prop) : (report «rabbi-elazar-b-shimon» True True False ∧ (True → n)) ↔ n := by
  unfold report at *
  grind

end Talmud.DifficultReflection
