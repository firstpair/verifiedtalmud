import VerifiedTalmud.Catalog

namespace Talmud.MiddlePetitions
open Catalog
set_option autoImplicit false

def petition (p : Person) (n i : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (3 < i ∧ i+3 ≤ n)

theorem exists_middle (n : Nat) : (∃ i, petition «rav-yehudah-b-yechezkel» n i) ↔ 7 ≤ n := by
  unfold petition at *
  constructor
  · grind
  · intro h
    exact ⟨4, by grind⟩

theorem from_end (n i : Nat) (h : petition «rav-yehudah-b-yechezkel» n i) : petition «rav-yehudah-b-yechezkel» n (n+1-i) ∧ i-4 ≤ n-7 := by
  unfold petition at *
  grind

end Talmud.MiddlePetitions
