import VerifiedTalmud.Catalog

namespace Talmud.FragrantService
open Catalog

/- SOURCE: Ketubot 61a:13.
MODELING: Pappa’s date example and the concluding rule. Compare the original conjunction with the English disjunction without deciding the intended idiom. -/

def exampleCase (p : Person) (aroma : Prop) (date : Prop) := p=«rav-pappa» ∧ date ∧ aroma

def literal (aroma : Prop) (sharp : Prop) := aroma ∧ sharp

def english (aroma : Prop) (sharp : Prop) := aroma ∨ sharp

theorem dateTest (aroma : Prop) (sharp : Prop) (date : Prop) : exampleCase «rav-pappa» aroma date → ((literal aroma sharp ↔ english aroma sharp) ↔ sharp) := by
  unfold exampleCase literal english at *
  grind

theorem boundaryCases (aroma : Prop) (sharp : Prop) : english aroma sharp ∧ ¬literal aroma sharp ↔ (aroma ↔ ¬sharp) := by
  unfold literal english at *
  grind

end Talmud.FragrantService
