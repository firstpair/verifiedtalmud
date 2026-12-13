import VerifiedTalmud.Catalog

namespace Talmud.BedBundle
open Catalog
set_option autoImplicit false

def bundle (p : Person) (b r : Nat) := p=«rabbi-yonah» ∧ (4*b+r=25 ∧ r<4)

theorem remainder (b r : Nat) (x : bundle «rabbi-yonah» b r) : b=6 ∧ r=1 ∧ b>r := by
  unfold bundle at *
  grind

theorem next (b r k : Nat) (x : bundle «rabbi-yonah» b r) : (4*(b+1)≤25+k ↔ 3≤k) ∧ (4*b+1=25 ∧ 4*(b+1)>25) := by
  unfold bundle at *
  grind

end Talmud.BedBundle
