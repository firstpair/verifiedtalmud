import VerifiedTalmud.Catalog

namespace Talmud.VesselEffects
open Catalog

/- SOURCE: Menachot 102b:20.
MODELING: Abaye distinguishes consecration for actual presentation from susceptibility to disqualification when the wrong vessel was used. Test whether a single undifferentiated status can explain the distinction. -/

def vesselEffects (p : Person) (presentable : Prop) (vulnerable : Prop) := p=abaye ∧ (¬presentable ∧ vulnerable)

theorem criterion (presentable : Prop) : ¬vesselEffects abaye presentable presentable := by
  unfold vesselEffects at *
  grind

theorem consequence (presentable : Prop) (vulnerable : Prop) (h : vesselEffects abaye presentable vulnerable) : (presentable → vulnerable) ∧ ¬(vulnerable → presentable) := by
  unfold vesselEffects at *
  grind

end Talmud.VesselEffects
