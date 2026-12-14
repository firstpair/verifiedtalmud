import VerifiedTalmud.Catalog
/-! 7b:10–11. The first flag selects Rav Yosef’s view; the second says he named a value, fifty dinars. Without a stated amount all agree no appraisal is needed. Rabba says no; Rav Yosef says yes, since a woman unskilled in appraisal does not rely on the figure. -/
namespace Talmud.SilkGarmentsAndAppraisal
open Catalog

def paragraph10 : List String := ["ההוא", "גברא", "דאקדיש", "בשיראי", "רבה", "אמר", "לא", "צריכי", "שומא", "רב", "יוסף", "אמר", "צריכי", "שומא", "אי", "דאמר", "לה", "בכל", "דהו", "כולי", "עלמא", "לא", "פליגי", "דלא", "צריכי", "שומא"]
def paragraph11 : List String := ["אי", "דאמר", "לה", "חמשין", "ולא", "שוו", "חמשין", "הא", "לא", "שוו", "כי", "פליגי", "דאמר", "חמשין", "ושוו", "חמשין", "רבה", "אמר", "לא", "צריכי", "שומא", "דהא", "שוו", "חמשין", "רב", "יוסף", "אמר", "צריכי", "שומא", "כיון", "דאיתתא", "לא", "בקיאה", "בשומא", "לא", "סמכה", "דעתה"]

def words : List String := paragraph10 ++ paragraph11
abbrev appraisalNeeded (yosefView statedAmount : Bool) : Bool := yosefView && statedAmount

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 3 = ["רבה", "אמר", "לא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 4 = ["רב", "יוסף", "אמר", "צריכי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 9 = ["בכל", "דהו", "כולי", "עלמא", "לא", "פליגי", "דלא", "צריכי", "שומא"]) ∧
    (appraisalNeeded y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 57).take 6 = ["לא", "בקיאה", "בשומא", "לא", "סמכה", "דעתה"]) ∧
    (appraisalNeeded true true = true ∧ appraisalNeeded false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilkGarmentsAndAppraisal
