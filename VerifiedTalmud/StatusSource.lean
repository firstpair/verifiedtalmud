import VerifiedTalmud.Catalog

namespace Talmud.StatusSource
open Catalog

/- SOURCE: Kiddushin 77b:16.
MODELING: Use Rava’s necessary priestly source condition for ḥalala status. A general prohibition by itself supplies no such source. -/

def statusSource (p : Person) (status : Prop) (priestly : Prop) (otherOnly : Prop) := p=rava ∧ ((status → priestly) ∧ (otherOnly → ¬priestly))

theorem criterion (status : Prop) (priestly : Prop) (otherOnly : Prop) (h : statusSource rava status priestly otherOnly) (o : otherOnly) : ¬status := by
  unfold statusSource at *
  grind

theorem consequence : statusSource rava True True False ∧ statusSource rava False True False := by
  unfold statusSource at *
  grind

end Talmud.StatusSource
