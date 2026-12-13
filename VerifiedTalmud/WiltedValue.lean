import VerifiedTalmud.Catalog

namespace Talmud.WiltedValue
open Catalog
set_option autoImplicit false

def redemption (p : Person) (w s e : Nat) := p=«rebbi-yudan-b-gadya» ∧ (w≤e ∧ e=s)

theorem sequence (w s e : Nat) (x : redemption «rebbi-yudan-b-gadya» w s e) : w≤s ∧ ¬redemption «rebbi-yudan-b-gadya» (s+1) s e := by
  unfold redemption at *
  grind

theorem delay (w s e k : Nat) (x : redemption «rebbi-yudan-b-gadya» w s e) : redemption «rebbi-yudan-b-gadya» w s (e+k) ↔ k=0 := by
  unfold redemption at *
  grind

end Talmud.WiltedValue
