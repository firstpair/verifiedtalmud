import VerifiedTalmud.Catalog

namespace Talmud.EnclosureRadius
open Catalog
set_option autoImplicit false

def radius (p : Person) (w x b : Nat) := p=«rabbi-elazar-b-pedat» ∧ (x≤w ∧ b=w-x+2000)

theorem gain (w x b : Nat) (q : radius «rabbi-elazar-b-pedat» w x b) : 2000≤b ∧ (b=2000 ↔ x=w) ∧ b-2000=w-x := by
  unfold radius at *
  grind

theorem both (w x a b : Nat) (q : radius «rabbi-elazar-b-pedat» w x a) (r : radius «rabbi-elazar-b-pedat» w (w-x) b) : a+b=w+4000 ∧ (a=b ↔ x+x=w) := by
  unfold radius at *
  grind

end Talmud.EnclosureRadius
