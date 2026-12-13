import VerifiedTalmud.Catalog

namespace Talmud.PriestErrorReports
open Catalog

/- SOURCE: Pesachim 17a:1–2.
MODELING: Model the priests' answer and the correct verdict as binary. Rav and Samuel judge the same response under possibly distinct standards. -/

def mistake (p : Person) (response : Prop) (trueRuling : Prop) := p=rav ∧ ¬(response ↔ trueRuling)

def correct (p : Person) (response : Prop) (trueRuling : Prop) := p=«shmuel-(amora)» ∧ (response ↔ trueRuling)

theorem standardsMustDiffer (response : Prop) (trueRuling : Prop) : mistake rav response trueRuling → ∀ r : Prop, correct «shmuel-(amora)» response r → ¬(r ↔ trueRuling) := by
  unfold mistake correct at *
  grind

theorem locatingTheDiscrepancy (response : Prop) (trueRuling : Prop) : correct «shmuel-(amora)» response trueRuling → ∀ r : Prop, (mistake rav r trueRuling ↔ ¬(response ↔ r)) := by
  unfold mistake correct at *
  grind

end Talmud.PriestErrorReports
