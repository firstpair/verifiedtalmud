import VerifiedTalmud.Catalog

namespace Talmud.InspectionIntervals
open Catalog
set_option autoImplicit false

def inspect (p : Person) (y u v : Nat) := p=«abaye» ∧ (y=7*u ∧ y=50*v)

theorem cycles (y u v : Nat) (x : inspect «abaye» y u v) (h : y>0) : 350≤y ∧ 14*v<2*u := by
  unfold inspect at *
  grind

theorem difference (y u v : Nat) (x : inspect «abaye» y u v) : 7*(2*u-2*v)=86*v ∧ (inspect «abaye» (y+350) (u+50) (v+7)) := by
  unfold inspect at *
  grind

end Talmud.InspectionIntervals
