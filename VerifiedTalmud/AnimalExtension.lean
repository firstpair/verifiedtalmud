import VerifiedTalmud.Catalog

namespace Talmud.AnimalExtension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:5.
MODELING: Model Zeira’s parallel forward transfer to a fixed other animal. Assume exclusive and exhaustive base status only where specified. -/

def parallel (p : Person) (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) := p=«rav-zera» ∧ (basePermit → otherPermit) ∧ (baseBan → otherBan)

theorem banOnlyGap (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) : (baseBan → otherBan) → (¬parallel «rav-zera» basePermit baseBan otherPermit otherBan ↔ basePermit ∧ ¬otherPermit) := by
  unfold parallel at *
  grind

theorem exclusiveStatus (basePermit : Prop) (baseBan : Prop) (otherPermit : Prop) (otherBan : Prop) : (baseBan ↔ ¬basePermit) → (otherBan ↔ ¬otherPermit) → (parallel «rav-zera» basePermit baseBan otherPermit otherBan ↔ (basePermit ↔ otherPermit)) := by
  unfold parallel at *
  grind

end Talmud.AnimalExtension
