import VerifiedTalmud.Catalog

namespace Talmud.HoverGap
open Catalog
set_option autoImplicit false

def gap (p : Person) (l h u : Nat) := p=«shimon-b-zoma» ∧ (0<u ∧ h=l+u)

theorem interior (l h u k : Nat) (x : gap «shimon-b-zoma» l h u) : (l<l+k ∧ l+k<h ↔ 0<k ∧ k<u) ∧ h-l=u := by
  unfold gap at *
  grind

theorem midpoint (l h u k : Nat) (x : gap «shimon-b-zoma» l h u) (a : l≤k) (b : k≤h) : (k-l=h-k ↔ 2*k=l+h) ∧ (k-l=h-k → 2*(k-l)=u) := by
  unfold gap at *
  grind

end Talmud.HoverGap
