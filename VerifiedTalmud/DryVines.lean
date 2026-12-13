import VerifiedTalmud.Catalog

namespace Talmud.DryVines
open Catalog
set_option autoImplicit false

def vines (p : Person) (r s t : Nat) := p=«rabbi-shimon-b-yehudah» ∧ (s<r ∧ r≤t)

theorem chronology (r s t : Nat) (h : vines «rabbi-shimon-b-yehudah» r s t) : s<t ∧ 0<r-s ∧ t-s=(r-s)+(t-r) := by
  unfold vines at *
  grind

theorem boundary (r s t k : Nat) (h : vines «rabbi-shimon-b-yehudah» r s t) (a : s≤k) (_b : k≤t) : (k<r ↔ k-s<r-s) ∧ (t<k+1 → r≤k) := by
  unfold vines at *
  grind

end Talmud.DryVines
