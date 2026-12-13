import VerifiedTalmud.Catalog

namespace Talmud.MatchedWares
open Catalog
set_option autoImplicit false

def premium (p : Person) (v c : Nat) := p=«amemar» ∧ (v≤c ∧ c-v≤v)

theorem double (v c : Nat) (h : v≤c) : premium «amemar» v c ↔ c≤2*v := by
  unfold premium at *
  grind

theorem budget (v c k : Nat) (x : premium «amemar» v c) : premium «amemar» v (c+k) ↔ k≤2*v-c := by
  unfold premium at *
  grind

end Talmud.MatchedWares
