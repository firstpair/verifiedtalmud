import VerifiedTalmud.Catalog

namespace Talmud.MussafIntersection
open Catalog
set_option autoImplicit false

def overlap (p : Person) (q : Nat) (i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (26≤q ∧ q<43 ∧ (q<24 ∨ (i ∧ q<28)))

theorem window (q : Nat) (i : Prop) : (overlap «rabbi-yehudah-b-ilai» q i ↔ i ∧ (q=26 ∨ q=27)) := by
  unfold overlap at *
  grind

theorem last (q : Nat) (x : overlap «rabbi-yehudah-b-ilai» q True) : (¬overlap «rabbi-yehudah-b-ilai» (q+1) True ↔ q=27) ∧ q+1<43 := by
  unfold overlap at *
  grind

end Talmud.MussafIntersection
