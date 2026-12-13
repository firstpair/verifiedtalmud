import VerifiedTalmud.Catalog

namespace Talmud.RestrictiveTrust
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:8:3.
MODELING: Compare Rabbi’s positive reliance for a specified source and restriction with the sages’ nonreliance. Leave spontaneous statements open. -/

def positive (p : Person) (sourceNamed : Prop) (restriction : Prop) (rely : Prop) := p=rabi ∧ (sourceNamed ∧ restriction → rely)

def neutral (rely : Prop) := ¬rely

theorem disputedGround (sourceNamed : Prop) (restriction : Prop) (rely : Prop) : neutral rely → (¬positive rabi sourceNamed restriction rely ↔ sourceNamed ∧ restriction) := by
  unfold positive neutral at *
  grind

theorem limitedForce (sourceNamed : Prop) : ¬sourceNamed → positive rabi sourceNamed True True ∧ positive rabi sourceNamed True False := by
  unfold positive at *
  grind

end Talmud.RestrictiveTrust
