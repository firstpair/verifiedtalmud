import VerifiedTalmud.Catalog

namespace Talmud.RecognizedTeaching
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 2:5:4.
MODELING: Use Jacob bar Idi’s Moses analogy to distinguish explicit mention from public attribution of the teaching. -/

def strictCase (explicitName : Prop) (credited : Prop) := credited ↔ explicitName

def known (p : Person) (explicitName : Prop) (recognized : Prop) (credited : Prop) := p=«rabbi-yaakov-b-idi» ∧ (credited ↔ explicitName ∨ recognized)

theorem unspokenCredit (explicitName : Prop) (recognized : Prop) (credited : Prop) : ¬(strictCase explicitName credited ↔ known «rabbi-yaakov-b-idi» explicitName recognized credited) ↔ recognized ∧ ¬explicitName := by
  unfold strictCase known at *
  grind

theorem creditDiagnosis (explicitName : Prop) (recognized : Prop) (credited : Prop) : known «rabbi-yaakov-b-idi» explicitName recognized credited → credited → ¬explicitName → recognized := by
  unfold known at *
  grind

end Talmud.RecognizedTeaching
