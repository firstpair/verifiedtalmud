import VerifiedTalmud.Catalog

namespace Talmud.BabylonBlessingCount
open Catalog
set_option autoImplicit false

def formulas (p : Person) (h m t : Nat) := p=«nebuchadnezzar» ∧ (h≤1 ∧ m≤2 ∧ t=3+h+min m 1)

theorem complete (h m t : Nat) (x : formulas «nebuchadnezzar» h m t) : (t=5 ↔ h=1 ∧ 0<m) := by
  unfold formulas at *
  grind

theorem shared (h m t : Nat) (x : formulas «nebuchadnezzar» h m t) : (t<3+h+m ↔ m=2) ∧ 3+h+m≤t+1 := by
  unfold formulas at *
  grind

end Talmud.BabylonBlessingCount
