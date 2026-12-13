import VerifiedTalmud.Catalog

namespace Talmud.MidnightBuffer
open Catalog
set_option autoImplicit false

def night (p : Person) (m d t : Nat) := p=«rabban-gamliel» ∧ (m<d ∧ m≤t ∧ t<d)

theorem delay (m d t k : Nat) (h : night «rabban-gamliel» m d t) : (night «rabban-gamliel» m d (t+k) ↔ k<d-t) ∧ d-t≤d-m := by
  unfold night at *
  grind

theorem advance (m d t k : Nat) (h : night «rabban-gamliel» m d t) (q : k≤t) : (¬night «rabban-gamliel» m d (t-k) ↔ t<m+k) ∧ t-k<d := by
  unfold night at *
  grind

end Talmud.MidnightBuffer
