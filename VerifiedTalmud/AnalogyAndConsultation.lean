import VerifiedTalmud.Catalog

namespace Talmud.AnalogyAndConsultation
open Catalog

/- SOURCE: Yevamot 109b:7.
MODELING: Model the stated judicial criticism as a conjunction, not an exhaustive theory of responsible judging. Teacher means an available superior. -/

def caseRule (compares : Prop) (teacher : Prop) (consulted : Prop) := compares ∧ teacher ∧ ¬consulted

theorem overbroadCriticism (compares : Prop) (teacher : Prop) (consulted : Prop) : compares ∧ ¬consulted ∧ ¬caseRule compares teacher consulted ↔ compares ∧ ¬consulted ∧ ¬teacher := by
  unfold caseRule at *
  grind

theorem whenInquiryMatters (compares : Prop) (teacher : Prop) : ¬(caseRule compares teacher True ↔ caseRule compares teacher False) ↔ compares ∧ teacher := by
  unfold caseRule at *
  grind

end Talmud.AnalogyAndConsultation
