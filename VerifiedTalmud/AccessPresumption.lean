import VerifiedTalmud.Catalog

namespace Talmud.AccessPresumption
open Catalog
set_option autoImplicit false

def access (p : Person) (i n c d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬(i ∧ n) ∧ (c ↔ n) ∧ (d ↔ ¬i))

theorem unclear (i n c d : Prop) (x : access «rabbi-yochanan-b-napacha» i n c d) : (¬(c ↔ d) ↔ ¬i ∧ ¬n) ∧ (c → d) := by
  unfold access at *
  grind

theorem certainty (i n c d : Prop) (x : access «rabbi-yochanan-b-napacha» i n c d) (h : c ↔ d) : (i ↔ ¬c) ∧ (n ↔ d) := by
  unfold access at *
  grind

end Talmud.AccessPresumption
