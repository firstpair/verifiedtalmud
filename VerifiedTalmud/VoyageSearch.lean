import VerifiedTalmud.Catalog

namespace Talmud.VoyageSearch
open Catalog
set_option autoImplicit false

def concern (p : Person) (d : Nat) (r c : Prop) := p=«rabbi-abba» ∧ (d≤30 ∨ ¬r ∨ c)

theorem exception (d : Nat) (r : Prop) : (¬concern «rabbi-abba» d r False ∧ concern «rabbi-abba» d r True) ↔ 30<d ∧ r := by
  unfold concern at *
  grind

theorem boundary (d : Nat) (r c : Prop) : (concern «rabbi-abba» d r c ∧ ¬concern «rabbi-abba» (d+1) r c) ↔ d=30 ∧ r ∧ ¬c := by
  unfold concern at *
  grind

end Talmud.VoyageSearch
