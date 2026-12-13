import VerifiedTalmud.Catalog

namespace Talmud.RefusalHistory
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (d t : Prop) := p=«rabbi-elazar-b-pedat» ∧ d ∨ p=«ulla» ∧ t

theorem single (d t : Prop) (x : ¬d) : ¬reconcile «rabbi-elazar-b-pedat» d t ∧ (reconcile «ulla» d t ↔ t) := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «ulla» := by decide
  unfold reconcile at *
  grind

theorem both (d t : Prop) : reconcile «rabbi-elazar-b-pedat» d t ∧ reconcile «ulla» d t ↔ d ∧ t := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «ulla» := by decide
  unfold reconcile at *
  grind

end Talmud.RefusalHistory
