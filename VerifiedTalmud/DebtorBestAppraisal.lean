import VerifiedTalmud.Catalog

namespace Talmud.DebtorBestAppraisal
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (n d g : Nat) (t r : Prop) := p=«abaye» ∧ ((t ↔ n≤g) ∧ (r ↔ d≤g))

theorem interval (n d g : Nat) (t r : Prop) (x : qualifies «abaye» n d g t r) : (t ∧ ¬r ↔ n≤g ∧ g<d) := by
  unfold qualifies at *
  grind

theorem monotone (n d g : Nat) (t r : Prop) (x : qualifies «abaye» n d g t r) (h : n≤d) : (r → t) ∧ ((t ↔ r) ↔ g<n ∨ d≤g) := by
  unfold qualifies at *
  grind

end Talmud.DebtorBestAppraisal
