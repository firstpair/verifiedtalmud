import VerifiedTalmud.Catalog

namespace Talmud.MidnightStudyWindow
open Catalog

/- SOURCE: Sanhedrin 16a:19.
MODELING: David's immediate response to the midnight music and study until dawn, modeled by elapsed ticks with dawn excluded. -/

def study (p : Person) (midnight : Nat) (dawn : Nat) (now : Nat) := p=«king-david» ∧ midnight≤now ∧ now<dawn

theorem remainingDuration (midnight : Nat) (dawn : Nat) (now : Nat) : study «king-david» midnight dawn now → 0<dawn-now ∧ now-midnight+(dawn-now)=dawn-midnight := by
  unfold study at *
  grind

theorem lastStudyTick (midnight : Nat) (dawn : Nat) (now : Nat) : midnight<dawn → (study «king-david» midnight dawn now ∧ ¬study «king-david» midnight dawn (now+1) ↔ now+1=dawn) := by
  unfold study at *
  grind

end Talmud.MidnightStudyWindow
