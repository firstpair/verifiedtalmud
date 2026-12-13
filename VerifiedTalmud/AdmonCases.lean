import VerifiedTalmud.Catalog

namespace Talmud.AdmonCases
open Catalog
set_option autoImplicit false

def endorsement (p : Person) (e n : Nat) := p=«rebbi-isaac-b-haqula» ∧ (e≤7 ∧ n≤7 ∧ e≤n)

theorem conflict (e n : Nat) (h : endorsement «rebbi-isaac-b-haqula» e n) : (n=0 → e=0) ∧ (0<e → 0<n) := by
  unfold endorsement at *
  grind

theorem underdetermined (e : Nat) : (endorsement «rebbi-isaac-b-haqula» e e ∧ endorsement «rebbi-isaac-b-haqula» e (e+1)) ↔ e<7 := by
  unfold endorsement at *
  grind

end Talmud.AdmonCases
