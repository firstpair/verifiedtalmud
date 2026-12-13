import VerifiedTalmud.Catalog

namespace Talmud.PurchaseInterval
open Catalog
set_option autoImplicit false

def waiting (p : Person) (m k : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (m+k≤12)

theorem room (m k : Nat) (h : waiting «rabbi-yehoshua-b-levi» m k) : k≤12-m ∧ (waiting «rabbi-yehoshua-b-levi» m (k+1) ↔ m+k<12) := by
  unfold waiting at *
  grind

theorem split (m a b : Nat) : (waiting «rabbi-yehoshua-b-levi» m (a+b) ↔ waiting «rabbi-yehoshua-b-levi» (m+a) b) ∧ (waiting «rabbi-yehoshua-b-levi» m (a+b) → waiting «rabbi-yehoshua-b-levi» m a) := by
  unfold waiting at *
  grind

end Talmud.PurchaseInterval
