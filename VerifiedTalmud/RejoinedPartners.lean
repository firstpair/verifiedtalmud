import VerifiedTalmud.Catalog

namespace Talmud.RejoinedPartners
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:4:8.
MODELING: Contrast an undivided estate and division followed by renewed partnership. Current joint ownership is common to both cases. -/

def record (divided : Prop) (agio : Prop) (tithe : Prop) := (agio ↔ divided) ∧ (tithe ↔ ¬divided)

theorem oneAssessment (divided : Prop) (agio : Prop) (tithe : Prop) : record divided agio tithe → (agio ↔ ¬tithe) := by
  unfold record at *
  grind

theorem reconstructingPriorDivision (agio : Prop) (tithe : Prop) : (∃ prior : Prop, record prior agio tithe) ↔ (agio ↔ ¬tithe) := by
  unfold record
  constructor
  · rintro ⟨d,h⟩
    grind
  · intro h
    exact ⟨agio, by grind⟩

end Talmud.RejoinedPartners
