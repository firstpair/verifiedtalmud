import VerifiedTalmud.Catalog

namespace Talmud.OrdinationPreference
open Catalog
set_option autoImplicit false

def eligible (p : Person) (r n : Nat) := p=«rav» ∧ (1≤r ∧ r≤3 ∧ 0<n ∧ r=1)

theorem row_priority (n s r : Nat) (x : eligible «rav» r n) (h : r<s ∧ s≤3) (v : 1<n) : ¬(eligible «rav» s 1) ∧ (1<n ∧ s>1) ∧ (∀ k : Nat, n≤k → eligible «rav» r k) := by
  unfold eligible at *
  grind

theorem moving_forward (r n : Nat) (h : 1<r ∧ r≤3) (k : 0<n) : (eligible «rav» (r-1) n ↔ r=2) ∧ ¬(eligible «rav» r 1) := by
  unfold eligible at *
  grind

end Talmud.OrdinationPreference
