import VerifiedTalmud.Catalog

namespace Talmud.OfficersPanels
open Catalog
set_option autoImplicit false

def stage (p : Person) (n s : Nat) := p=«rav-yosef-b-chiyya» ∧ (s≤2 ∧ n=3+2*s)

theorem margin (n s : Nat) (h : stage «rav-yosef-b-chiyya» n s) (v : Nat) : 2*v>n ↔ v≥2+s := by
  unfold stage at *
  grind

theorem adjacent (n s m t : Nat) (x : stage «rav-yosef-b-chiyya» n s) (y : stage «rav-yosef-b-chiyya» m t) : (m=n+2 ↔ t=s+1) ∧ (m>n → m≤n+4) := by
  unfold stage at *
  grind

end Talmud.OfficersPanels
