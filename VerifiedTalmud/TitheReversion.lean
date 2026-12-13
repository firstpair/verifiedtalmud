import VerifiedTalmud.Catalog

namespace Talmud.TitheReversion
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:2:6.
MODELING: Yohanan’s nonreversion case. Keep unresolved the anonymous allocation between Zeira and Hila. -/

def rule (p : Person) (bought : Prop) (blemished : Prop) (redeemed : Prop) (returns : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (bought → blemished → redeemed → ¬returns)

theorem evidenceAgainstReversion (bought : Prop) (blemished : Prop) (redeemed : Prop) (returns : Prop) : rule «rabbi-yochanan-b-napacha» bought blemished redeemed returns → bought → redeemed → returns → ¬blemished := by
  unfold rule at *
  grind

theorem noPrematureInference (bought : Prop) (blemished : Prop) : bought → blemished → rule «rabbi-yochanan-b-napacha» bought blemished False True ∧ rule «rabbi-yochanan-b-napacha» bought blemished False False := by
  unfold rule at *
  grind

end Talmud.TitheReversion
