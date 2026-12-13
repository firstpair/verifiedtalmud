import VerifiedTalmud.Catalog

namespace Talmud.DocumentRestatement
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:7:3.
MODELING: Compare the basic correction rule with the additional substance requirement transmitted by Zeira in Rav’s name. Fix suitable placement. -/

def ordinary (main : Prop) (restated : Prop) := ¬main ∨ restated

def strictRule (p : Person) (main : Prop) (restated : Prop) (substance : Prop) := p=rav ∧ (¬main ∨ (restated ∧ substance))

theorem materialDistinction (main : Prop) (restated : Prop) (substance : Prop) : ordinary main restated ∧ ¬strictRule rav main restated substance ↔ main ∧ restated ∧ ¬substance := by
  unfold ordinary strictRule at *
  grind

theorem routineMatter (main : Prop) (restated : Prop) (substance : Prop) : ¬main → ordinary main restated ∧ strictRule rav main restated substance := by
  unfold ordinary strictRule at *
  grind

end Talmud.DocumentRestatement
