import VerifiedTalmud.Catalog

namespace Talmud.HanukkahException
open Catalog

/- SOURCE: Rosh Hashanah 18b:12–14.
MODELING: Model Abaye’s objection to Yosef’s original proposal as mutual dependence of festival and observance. Compare the replacement publicity rationale as an independent sufficient premise. -/

def cycle (p : Person) (festival : Prop) (mitzva : Prop) := p=abaye ∧ (mitzva → festival) ∧ (festival → mitzva)

def publicity (p : Person) (festival : Prop) (famous : Prop) := p=«rav-yosef-b-chiyya» ∧ (famous → festival)

theorem jointCancellation  : cycle abaye False False ∧ cycle abaye True True := by
  unfold cycle at *
  grind

theorem publicRationale (festival : Prop) (mitzva : Prop) (famous : Prop) : cycle abaye festival mitzva → publicity «rav-yosef-b-chiyya» festival famous → famous → festival ∧ mitzva := by
  unfold cycle publicity at *
  grind

end Talmud.HanukkahException
