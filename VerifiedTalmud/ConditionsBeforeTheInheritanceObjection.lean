import VerifiedTalmud.Catalog
import VerifiedTalmud.MinorWifeInheritanceViews
/-! 89b:8–10. For Beit Shammai add canopy entry to full height. For Rabbi Eliezer add maturity to the act named in the preceding baraita. In each pair let a denote the original test and c the additional requirement. The reply gives a separate monetary route through judicial control of property. Test whether the observed change admits this explanation even with no general override assumed. -/
namespace Talmud.ConditionsBeforeTheInheritanceObjection
open Catalog

def paragraph8 : List String := ["ב\"ש", "אומרים", "משתעמוד", "בקומתה", "אע\"ג", "דלא", "נכנסה", "לחופה", "אימא", "משתעמוד", "בקומתה", "ותכנס", "לחופה", "והכי", "קאמרו", "ליה", "ב\"ש", "לב\"ה", "דקאמריתו", "משתכנס", "לחופה", "אי", "עמדה", "בקומתה", "מהניא", "לה", "חופה", "ואי", "לא", "לא", "מהניא", "לה", "חופה"]
def paragraph9 : List String := ["ר'", "אליעזר", "אומר", "משתבעל", "והאמר", "ר'", "אליעזר", "אין", "מעשה", "קטנה", "כלום", "אימא", "משתגדיל", "ותבעל"]
def paragraph10 : List String := ["קתני", "מיהת", "יורשה", "והא", "הכא", "דמדאורייתא", "אבוה", "ירית", "לה", "ומדרבנן", "ירית", "לה", "בעל", "הפקר", "ב\"ד", "היה", "הפקר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev earlier1502 := Talmud.MinorWifeInheritanceViews.words.drop 33
abbrev revised1502 (condition act : Bool) := condition && act
abbrev transfer1502 (general monetary authority : Bool) := general || (monetary && authority)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 33).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 4 = ["משתעמוד", "בקומתה", "ותכנס", "לחופה"] ∧
     (words.drop 44).take 3 = ["אימא", "משתגדיל", "ותבעל"]) ∧
    (earlier1502.take 2 = ["רבי","אליעזר"] ∧ (revised1502 c a ≠ a ↔ a = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 52).take 12 = ["דמדאורייתא", "אבוה", "ירית", "לה", "ומדרבנן", "ירית", "לה", "בעל", "הפקר", "ב\"ד", "היה", "הפקר"]) ∧
    (transfer1502 false m p = transfer1502 true m p ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.ConditionsBeforeTheInheritanceObjection
