import VerifiedTalmud.Catalog

namespace Talmud.FeastTransfer
open Catalog
set_option autoImplicit false

def transfer (p : Person) (r s m : Nat) := p=«rabbi-abahu» ∧ (r<s ∧ s<m)

theorem gap (r s m : Nat) (x : transfer «rabbi-abahu» r s m) : r+2≤m ∧ ¬(r=m) := by
  unfold transfer at *
  grind

theorem minimum (r s m : Nat) (x : transfer «rabbi-abahu» r s m) : (m=r+2 ↔ r+1=s ∧ s+1=m) := by
  unfold transfer at *
  grind

end Talmud.FeastTransfer
