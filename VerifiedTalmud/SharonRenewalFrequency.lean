import VerifiedTalmud.Catalog

namespace Talmud.SharonRenewalFrequency
open Catalog
set_option autoImplicit false

def rate (p : Person) (a r : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (r=2*a)

theorem mean (a r : Nat) (x : rate «rabbi-eliezer-b-hyrcanus» a r) (h : 0<a) : 3*r<7*a ∧ 7*a<4*r := by
  unfold rate at *
  grind

theorem unequal (r u v : Nat) (x : rate «rabbi-eliezer-b-hyrcanus» 1 r) (h : u+v=7 ∧ 0<u) (k : u≤v) : u<2*r ∧ 2*r≤v ∧ v-u≥1 ∧ v≤6 := by
  unfold rate at *
  grind

end Talmud.SharonRenewalFrequency
