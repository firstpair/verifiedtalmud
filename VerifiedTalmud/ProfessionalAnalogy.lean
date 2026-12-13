import VerifiedTalmud.Catalog

namespace Talmud.ProfessionalAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:9.
MODELING: Yohanan’s license for a professional healer is extended by analogy here. Keep applicability explicit and leave aside the extra damaged English ending. -/

def bridge (p : Person) (trained : Prop) (allowed : Prop) (applies : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (applies → trained → allowed)

theorem deniedCase (trained : Prop) (allowed : Prop) (applies : Prop) : trained → ¬allowed → (bridge «rabbi-yochanan-b-napacha» trained allowed applies ↔ ¬applies) := by
  unfold bridge at *
  grind

theorem noConverse  : bridge «rabbi-yochanan-b-napacha» False True True ∧ ¬bridge «rabbi-yochanan-b-napacha» True False True := by
  unfold bridge at *
  grind

end Talmud.ProfessionalAnalogy
