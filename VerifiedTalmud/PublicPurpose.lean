import VerifiedTalmud.Catalog

namespace Talmud.PublicPurpose
open Catalog
set_option autoImplicit false

def objection (p : Person) (n : Nat) (a : Prop) := p=«rabbi-yonah» ∧ (10≤n ∧ a)

theorem intent (n : Nat) (a : Prop) (x : ¬objection «rabbi-yonah» n a) (y : 10≤n) : ¬a ∧ ¬objection «rabbi-yonah» (n+1) a := by
  unfold objection at *
  grind

theorem boundary (n : Nat) (a : Prop) : (¬objection «rabbi-yonah» n a ∧ objection «rabbi-yonah» (n+1) a) ↔ n=9 ∧ a := by
  unfold objection at *
  grind

end Talmud.PublicPurpose
