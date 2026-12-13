import VerifiedTalmud.Catalog

namespace Talmud.SynagogueAvailability
open Catalog
set_option autoImplicit false

def available (p : Person) (n f : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (10≤f ∧ f≤n)

theorem short (n f : Nat) (h : f≤n) (a : 10≤n) (b : ¬available «rav-yehudah-b-yechezkel» n f) : 0<10-f ∧ 10-f≤n-f := by
  unfold available at *
  grind

theorem change (n f k : Nat) (h : available «rav-yehudah-b-yechezkel» n f) (x : k≤f) : ¬available «rav-yehudah-b-yechezkel» n (f-k) ↔ f-10<k := by
  unfold available at *
  grind

end Talmud.SynagogueAvailability
