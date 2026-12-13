import VerifiedTalmud.Catalog

namespace Talmud.ConditionalReplacement
open Catalog

/- SOURCE: Kiddushin 55b:1–2.
MODELING: Yohanan waits for a blemish before the two conditional replacements. Include the subsequent thanksgiving proposal and its bread as a separate additional obligation. -/

def conditionalReplacement (p : Person) (blemish : Prop) (thanksgiving : Prop) (bread : Prop) (replacements : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (blemish ∧ (thanksgiving → bread ∧ replacements=3) ∧ (¬thanksgiving → replacements=2))

theorem criterion (blemish : Prop) (thanksgiving : Prop) (bread : Prop) (replacements : Nat) (h : conditionalReplacement «rabbi-yochanan-b-napacha» blemish thanksgiving bread replacements) : replacements=3 ↔ thanksgiving ∧ bread := by
  unfold conditionalReplacement at *
  grind

theorem consequence (blemish : Prop) (thanksgiving : Prop) (replacements : Nat) : conditionalReplacement «rabbi-yochanan-b-napacha» blemish thanksgiving False replacements ↔ blemish ∧ ¬thanksgiving ∧ replacements=2 := by
  unfold conditionalReplacement at *
  grind

end Talmud.ConditionalReplacement
