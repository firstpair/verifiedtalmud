import VerifiedTalmud.Catalog

namespace Talmud.MoistQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 8:5:1–2.
MODELING: Model Yohanan’s unresolved moisture question. Restrict to the two reported yields. Test uniform application against a hypothetical extension of splitting for moist trees, without deciding the question. -/

def splitGain (p : Person) (exceptional moist exact : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exact ∨ (moist ∧ exceptional))

theorem openCase (m e : Prop) : splitGain «rabbi-yochanan-b-napacha» True m e ∧ ¬splitGain «rabbi-yochanan-b-napacha» False m e ↔ m ∧ ¬e := by
  unfold splitGain at *
  grind

theorem dry (e a b : Prop) : splitGain «rabbi-yochanan-b-napacha» a False e ↔ splitGain «rabbi-yochanan-b-napacha» b False e := by
  unfold splitGain at *
  grind

end Talmud.MoistQuestion
