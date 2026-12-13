import VerifiedTalmud.Catalog

namespace Talmud.ClusterCapacity
open Catalog
set_option autoImplicit false

def board (p : Person) (g n b : Nat) := p=«rabbi-chiyya» ∧ (g≤b ∧ n<g)

theorem extend (g n b k : Nat) (x : board «rabbi-chiyya» g n b) : board «rabbi-chiyya» g n (b+k) ∧ n<b := by
  unfold board at *
  grind

theorem possible (n b : Nat) : (∃ g, board «rabbi-chiyya» g n b) ↔ n<b := by
  constructor
  · rintro ⟨g,h⟩
    exact (extend g n b 0 h).2
  · intro h
    exact ⟨b,rfl,Nat.le_refl b,h⟩

end Talmud.ClusterCapacity
