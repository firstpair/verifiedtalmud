import VerifiedTalmud.Catalog

namespace Talmud.PatronIntermediary
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:18.
MODELING: Yudan contrasts mediated access with immediate response to direct prayer. Model obtaining a hearing, not obtaining a particular outcome. -/

def human (messenger : Prop) (admitted : Prop) := messenger ∧ admitted

def divine (p : Person) (cry : Prop) := p=«rabbi-yudan» ∧ cry

theorem barrierBypassed (messenger : Prop) (admitted : Prop) (cry : Prop) : divine «rabbi-yudan» cry ∧ ¬human messenger admitted ↔ cry ∧ (¬messenger ∨ ¬admitted) := by
  unfold human divine at *
  grind

theorem uncertainAdmission (messenger : Prop) (cry : Prop) : ¬((human messenger True ↔ divine «rabbi-yudan» cry) ↔ (human messenger False ↔ divine «rabbi-yudan» cry)) ↔ messenger := by
  unfold human divine at *
  grind

end Talmud.PatronIntermediary
