import VerifiedTalmud.Catalog

namespace Talmud.ExitPrerequisite
open Catalog
set_option autoImplicit false

def ready (p : Person) (t x : Nat) (r : Prop) := p=«rabbi-elazar-b-pedat» ∧ (r ∨ x≤t)

theorem pending (t x : Nat) : (ready «rabbi-elazar-b-pedat» t x True ∧ ¬ready «rabbi-elazar-b-pedat» t x False) ↔ t<x := by
  unfold ready at *
  grind

theorem wait (t x k : Nat) (y : t<x) : ready «rabbi-elazar-b-pedat» (t+k) x False ↔ x-t≤k := by
  unfold ready at *
  grind

end Talmud.ExitPrerequisite
