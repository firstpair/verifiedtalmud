import VerifiedTalmud.Catalog

namespace Talmud.CourtRelocationGap
open Catalog
set_option autoImplicit false

def timeline (p : Person) (c d t j : Nat) := p=«rav-yitzhak-b-avudimi» ∧ (c+40=d ∧ (j<c) ∧ d≤t)

theorem span (c d t j : Nat) (x : timeline «rav-yitzhak-b-avudimi» c d t j) : 40<t-j ∧ t-j=(c-j)+40+(t-d) := by
  unfold timeline at *
  grind

theorem career (c d t j s : Nat) (x : timeline «rav-yitzhak-b-avudimi» c d t j) (h : s≤j) : s+40<t ∧ t-s≥t-j := by
  unfold timeline at *
  grind

end Talmud.CourtRelocationGap
