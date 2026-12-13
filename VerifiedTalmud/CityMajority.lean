import VerifiedTalmud.Catalog

namespace Talmud.CityMajority
open Catalog
set_option autoImplicit false

def passes (p : Person) (refugees others elders : Nat) :=
  p = «rabbi-elazar-b-pedat» ∧ 2*refugees ≤ refugees+others ∧ 0 < elders

theorem threshold (r n e k : Nat) :
    passes «rabbi-elazar-b-pedat» (r+k) n e ↔
      passes «rabbi-elazar-b-pedat» r n e ∧ k ≤ n-r := by
  simp [passes]
  omega

theorem tie (r e : Nat) :
    passes «rabbi-elazar-b-pedat» r r e ∧
    ¬passes «rabbi-elazar-b-pedat» (r+1) r e ↔ 0 < e := by
  simp [passes]
  omega

end Talmud.CityMajority
