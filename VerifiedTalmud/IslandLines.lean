import VerifiedTalmud.Catalog

namespace Talmud.IslandLines
open Catalog
set_option autoImplicit false

def betweenLines (p : Person) (s n y : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (s<y ∧ y<n)

theorem connected (s n a b c : Nat) (x : betweenLines «rabbi-yehudah-b-ilai» s n a) (w : betweenLines «rabbi-yehudah-b-ilai» s n c) (h : a≤b ∧ b≤c) : betweenLines «rabbi-yehudah-b-ilai» s n b := by
  unfold betweenLines at *
  grind

theorem length (s n : Nat) (h : s<n) : (∃ y, betweenLines «rabbi-yehudah-b-ilai» s n y) ↔ s+1<n := by
  unfold betweenLines
  constructor
  · grind
  · intro e
    exact ⟨s+1, by grind⟩

end Talmud.IslandLines
