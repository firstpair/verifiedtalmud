import VerifiedTalmud.Catalog

namespace Talmud.LastInspection
open Catalog
set_option autoImplicit false

def affected (p : Person) (l n k : Nat) := p=«rabban-gamliel» ∧ (l<k ∧ k≤n)

theorem one (l n k : Nat) (x : l+1=n) : (affected «rabban-gamliel» l n k ↔ k=n) := by
  unfold affected at *
  grind

theorem earlier (l m n k : Nat) (x : m<l) (h : affected «rabban-gamliel» l n k) : affected «rabban-gamliel» m n k ∧ affected «rabban-gamliel» m n l ∧ ¬ affected «rabban-gamliel» l n l := by
  unfold affected at *
  grind

end Talmud.LastInspection
