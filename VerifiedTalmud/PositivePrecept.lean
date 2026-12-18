import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PositivePrecept
open Catalog

/- SOURCE: Yevamot 60a:7.
MODELING: Ashi attributes the disagreement to extending priestly disqualification to violation of a positive command. Hold all other requirements fixed and separate a sufficient independent ground. -/

def positivePrecept (p : Person) (positive : Prop) (independent : Prop) (extend : Prop) := p=«rav-ashi» ∧ (independent ∨ (positive ∧ extend))

def attribution7 : List String := ["רב", "אשי", "אמר", "ביש", "חלל", "מחייבי", "עשה", "קמיפלגי", "רבי", "אליעזר", "בן", "יעקב", "סבר", "יש", "חלל", "מחייבי", "עשה", "ורבנן", "סברי", "אין", "חלל", "מחייבי", "עשה"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-60a» then decide ((attribution7.drop 8).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem criterion (positive : Prop) (independent : Prop) : (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    (positivePrecept «rav-ashi» positive independent True ∧ ¬positivePrecept «rav-ashi» positive independent False ↔ positive ∧ ¬independent) := by
  refine ⟨by decide, ?_⟩
  unfold positivePrecept at *
  grind

theorem consequence (positive : Prop) (independent : Prop) : (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    ((positivePrecept «rav-ashi» positive independent True ↔ positivePrecept «rav-ashi» positive independent False) ↔ independent ∨ ¬positive) := by
  refine ⟨by decide, ?_⟩
  unfold positivePrecept at *
  grind

end Talmud.PositivePrecept
