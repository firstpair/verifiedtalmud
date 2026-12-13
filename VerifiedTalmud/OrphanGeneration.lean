import VerifiedTalmud.Catalog

namespace Talmud.OrphanGeneration
open Catalog
set_option autoImplicit false

def hearing (p : Person) (a b c : Nat) := p=«rabbi-elazar-b-azaryah» ∧ (a≤2 ∧ b≤2 ∧ c≤2 ∧ a+b+c=6)

theorem full (a b c : Nat) (x : hearing «rabbi-elazar-b-azaryah» a b c) : a=2 ∧ b=2 ∧ c=2 := by
  unfold hearing at *
  grind

theorem missing (a b c : Nat) (x : hearing «rabbi-elazar-b-azaryah» a b c) : ¬hearing «rabbi-elazar-b-azaryah» (a-1) b c ∧ ¬hearing «rabbi-elazar-b-azaryah» a (b-1) c ∧ a+b>c := by
  unfold hearing at *
  grind

end Talmud.OrphanGeneration
