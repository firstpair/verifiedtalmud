import VerifiedTalmud.Catalog

namespace Talmud.HavdalahSpan
open Catalog
set_option autoImplicit false

def number (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (3≤n ∧ n≤7)

theorem add (n k : Nat) (x : number «rabbi-yochanan-b-napacha» n) : (number «rabbi-yochanan-b-napacha» (n+k) ↔ k≤7-n) ∧ (7-n≤4) := by
  unfold number at *
  grind

theorem symmetric (n k : Nat) (x : number «rabbi-yochanan-b-napacha» n) : (number «rabbi-yochanan-b-napacha» (n+k) ∧ number «rabbi-yochanan-b-napacha» (n-k) → k≤2) ∧ ((number «rabbi-yochanan-b-napacha» (n+2) ∧ number «rabbi-yochanan-b-napacha» (n-2)) ↔ n=5) := by
  unfold number at *
  grind

end Talmud.HavdalahSpan
