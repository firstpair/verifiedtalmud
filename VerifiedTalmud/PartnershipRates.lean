import VerifiedTalmud.Catalog

namespace Talmud.PartnershipRates
open Catalog
set_option autoImplicit false

def double (p : Person) (v n : Nat) := p=«rabbi-abahu» ∧ n=2*v

theorem sheep (v n : Nat) (x : double «rabbi-abahu» v n) (a : 0<v) : 4*v-n=n ∧ n<4*v := by
  unfold double at *
  grind

theorem ox (v n : Nat) (x : double «rabbi-abahu» v n) : 5*v-n=(4*v-n)+v ∧ (n=5*v ↔ v=0) := by
  unfold double at *
  grind

end Talmud.PartnershipRates
