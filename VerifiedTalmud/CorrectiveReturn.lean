import VerifiedTalmud.Catalog

namespace Talmud.CorrectiveReturn
open Catalog
set_option autoImplicit false

def discovery (p : Person) (c r m : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((c ∧ ¬r ∧ m) ∨ (¬c ∧ r ∧ ¬m))

theorem remedy (c r m : Prop) (h : discovery «rabbi-elazar-b-pedat» c r m) : (r ↔ ¬m) ∧ (r ↔ ¬c) := by
  unfold discovery at *
  grind

theorem same (c r m d u v : Prop) (h : discovery «rabbi-elazar-b-pedat» c r m) (k : discovery «rabbi-elazar-b-pedat» d u v) : (r ↔ u) ↔ (c ↔ d) := by
  unfold discovery at *
  grind

end Talmud.CorrectiveReturn
