import VerifiedTalmud.Catalog

namespace Talmud.HardAndSoftCategories
open Catalog

/- SOURCE: Yevamot 21a:4.
MODELING: Represent Rava's hint by the inferred milder class and the proposed identification with secondary relationships. Distinguish inference from identification. -/

def contrastRule (p : Person) (contrast : Prop) (mild : Prop) := p=rava ∧ (contrast → mild)

def identify (secondary : Prop) (mild : Prop) := mild ↔ secondary

theorem requiredBridge (contrast : Prop) (secondary : Prop) (mild : Prop) : contrastRule rava contrast mild → identify secondary mild → ¬secondary → ¬contrast := by
  unfold contrastRule identify at *
  grind

theorem unidentifiedAlternative (contrast : Prop) (secondary : Prop) (mild : Prop) : contrast → ¬secondary → (contrastRule rava contrast mild ∧ ¬identify secondary mild ↔ mild) := by
  unfold contrastRule identify at *
  grind

end Talmud.HardAndSoftCategories
