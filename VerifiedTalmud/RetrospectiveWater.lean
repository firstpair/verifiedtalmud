import VerifiedTalmud.Catalog

namespace Talmud.RetrospectiveWater
open Catalog
set_option autoImplicit false

def spring (p : Person) (i t : Nat) (r : Prop) := p=«rabbi-yirmeyah» ∧ (r ∨ t≤i)

theorem dispute (i t : Nat) : (spring «rabbi-yirmeyah» i t True ∧ ¬spring «rabbi-yirmeyah» i t False) ↔ i<t := by
  unfold spring at *
  grind

theorem delay (i t k : Nat) : (¬spring «rabbi-yirmeyah» i t False ∧ spring «rabbi-yirmeyah» (i+k) t False) ↔ i<t ∧ t-i≤k := by
  unfold spring at *
  grind

end Talmud.RetrospectiveWater
