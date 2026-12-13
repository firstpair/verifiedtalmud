import VerifiedTalmud.Catalog

namespace Talmud.TwoKindsDoubt
open Catalog

/- SOURCE: Ketubot 14a:1–3.
MODELING: Contrast Abaye’s majority objection with Yosef’s limitation to prospective decisions. Ignore the independent admission. -/

def objection (p : Person) (majority : Prop) (relied : Prop) := p=abaye ∧ (relied → majority)

def answer (p : Person) (majority : Prop) (priorAct : Prop) (relied : Prop) := p=«rav-yosef-b-chiyya» ∧ (relied ∧ ¬priorAct → majority)

theorem decisiveSetting (majority : Prop) (priorAct : Prop) (relied : Prop) : answer «rav-yosef-b-chiyya» majority priorAct relied ∧ ¬objection abaye majority relied ↔ relied ∧ priorAct ∧ ¬majority := by
  unfold objection answer at *
  grind

theorem beforeAction (majority : Prop) (priorAct : Prop) (relied : Prop) : ¬priorAct → (objection abaye majority relied ↔ answer «rav-yosef-b-chiyya» majority priorAct relied) := by
  unfold objection answer at *
  grind

end Talmud.TwoKindsDoubt
