import VerifiedTalmud.Catalog

namespace Talmud.AttributionRange
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:1:11–13.
MODELING: Compare the two scopes of attribution to Eliezer across the three adjacent cases. Variables denote attributed statements, not eligibility. -/

def lastOnly (p : Person) (king : Prop) (bride : Prop) (mother : Prop) := p=Person.eliezer ∧ mother ∧ ¬king ∧ ¬bride

def allThree (p : Person) (king : Prop) (bride : Prop) (mother : Prop) := p=Person.eliezer ∧ mother ∧ king ∧ bride

theorem sharedCertainty (king : Prop) (bride : Prop) (mother : Prop) : lastOnly Person.eliezer king bride mother ∨ allThree Person.eliezer king bride mother ↔ mother ∧ (king ↔ bride) := by
  unfold lastOnly allThree at *
  grind

theorem discriminatingEvidence (king : Prop) (bride : Prop) (mother : Prop) : lastOnly Person.eliezer king bride mother ∨ allThree Person.eliezer king bride mother → (bride ↔ allThree Person.eliezer king bride mother) := by
  unfold lastOnly allThree at *
  grind

end Talmud.AttributionRange
