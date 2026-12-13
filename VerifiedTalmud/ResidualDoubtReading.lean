import VerifiedTalmud.Catalog

namespace Talmud.ResidualDoubtReading
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:7:3.
MODELING: Compare Hiyya’s requirement for unresolved doubt with the objection to relying on bodily signs alone. Model separation evidence as an alternative possible ground for resolving the specific case. -/

def report (p : Person) (uncertain : Prop) (mourn : Prop) := p=«rabbi-chiyya» ∧ (uncertain → mourn)

def evidence (uncertain : Prop) (physical : Prop) (separation : Prop) := (¬uncertain → physical ∨ separation) ∧ (physical ∧ ¬separation → uncertain)

theorem necessityOfAdditionalEvidence (uncertain : Prop) (mourn : Prop) (physical : Prop) (separation : Prop) : report «rabbi-chiyya» uncertain mourn → evidence uncertain physical separation → ¬mourn → separation ∧ ¬uncertain := by
  unfold report evidence at *
  grind

theorem signsInsufficient (uncertain : Prop) (mourn : Prop) (physical : Prop) (separation : Prop) : report «rabbi-chiyya» uncertain mourn → evidence uncertain physical separation → ¬separation → uncertain ∧ mourn := by
  unfold report evidence at *
  grind

end Talmud.ResidualDoubtReading
