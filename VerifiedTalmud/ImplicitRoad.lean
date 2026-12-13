import VerifiedTalmud.Catalog

namespace Talmud.ImplicitRoad
open Catalog
set_option autoImplicit false

def access (p : Person) (i n a b : Prop) := p=«rabbi-akiva» ∧ (¬(i ∧ n) ∧ (a ↔ n) ∧ (b ↔ ¬i))

theorem uncertain (i n a b : Prop) (x : access «rabbi-akiva» i n a b) : (¬a ∧ b ↔ ¬i ∧ ¬n) ∧ (a → b) := by
  unfold access at *
  grind

theorem agreement (i n a b : Prop) (x : access «rabbi-akiva» i n a b) : ((a ↔ b) ↔ i ∨ n) ∧ (a ∧ b ↔ n) := by
  unfold access at *
  grind

end Talmud.ImplicitRoad
