import VerifiedTalmud.Catalog

namespace Talmud.DownAndClassification
open Catalog

/- SOURCE: Chullin 58b:11–12.
MODELING: Model Rava's objection to a common ground. The two predicates stand for relevance of down to protection and inclusion for the consumption-intent measure respectively. Treat the proposed divergence as possible only. -/

def common (protection : Prop) (consumption : Prop) := protection ↔ consumption

def yehuda (p : Person) (protection : Prop) (consumption : Prop) := p=«rabbi-yehudah-b-ilai» ∧ protection ∧ ¬consumption

def yishmael (p : Person) (protection : Prop) (consumption : Prop) := p=«rabbi-yishmael-b-elisha» ∧ consumption ∧ ¬protection

theorem completeSeparation (protection : Prop) (consumption : Prop) : ¬common protection consumption ↔ yehuda «rabbi-yehudah-b-ilai» protection consumption ∨ yishmael «rabbi-yishmael-b-elisha» protection consumption := by
  unfold common yehuda yishmael at *
  grind

theorem protectiveEvidenceAlone (protection : Prop) (consumption : Prop) : protection → ¬yishmael «rabbi-yishmael-b-elisha» protection consumption ∧ (yehuda «rabbi-yehudah-b-ilai» protection consumption ↔ ¬consumption) := by
  unfold yehuda yishmael at *
  grind

end Talmud.DownAndClassification
