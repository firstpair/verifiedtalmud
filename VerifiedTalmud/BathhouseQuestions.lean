import VerifiedTalmud.Catalog

namespace Talmud.BathhouseQuestions
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:11.
MODELING: For the two locations and two matching topics use true for bathhouse. Compare Joshua ben Levi’s positive allowance with the negative reading of the closing teaching. Silence on other combinations is preserved. -/

def allowed (p : Person) (bath : Prop) (topic : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((bath ∧ topic) ∨ (¬bath ∧ ¬topic))

theorem pairingCondition (bath : Prop) (topic : Prop) : allowed «rabbi-yehoshua-b-levi» bath topic ↔ (bath ↔ topic) := by
  unfold allowed at *
  grind

theorem differentSetting (bath : Prop) (topic : Prop) : allowed «rabbi-yehoshua-b-levi» bath topic ↔ ¬allowed «rabbi-yehoshua-b-levi» (¬bath) topic := by
  unfold allowed at *
  grind

end Talmud.BathhouseQuestions
