import VerifiedTalmud.Catalog

namespace Talmud.NameDeficit
open Catalog
set_option autoImplicit false

def matchCount (p : Person) (n m k : Nat) := p=«rabbi-levi» ∧ (k≤n ∧ n-k+m=18)

theorem missing (k : Nat) (x : matchCount «rabbi-levi» 17 1 k) : k=0 ∧ ¬matchCount «rabbi-levi» 17 0 k := by
  unfold matchCount at *
  grind

theorem adjust (n m k : Nat) (h : matchCount «rabbi-levi» n m k) : (matchCount «rabbi-levi» n (m+1) (k+1) ↔ k<n) ∧ ¬matchCount «rabbi-levi» n (m+1) k := by
  unfold matchCount at *
  grind

end Talmud.NameDeficit
