import VerifiedTalmud.Catalog
/-! 71a:14–15. Code 1 stands for “my master, High Priest, we did your mission”, code 2 for “Reviver of the living, we did His mission”. The first flag marks scholars taking leave, the second that it is in Pumbedita, where Rabba reports the custom. -/
namespace Talmud.ReportToTheHighPriest
open Catalog

def paragraph14 : List String := ["אתי", "משלח", "מצאו", "בשוק", "לכהן", "גדול", "אומר", "לו", "אישי", "כ\"ג", "עשינו", "שליחותך", "מצאו", "בביתו", "אומר", "לו", "מחיה", "חיים", "עשינו", "שליחותו"]
def paragraph15 : List String := ["אמר", "רבה", "כי", "מיפטרי", "רבנן", "מהדדי", "בפומבדיתא", "אמרי", "הכי", "מחיה", "חיים", "יתן", "לך", "חיים", "ארוכים", "וטובים", "ומתוקנין"]

def words : List String := paragraph14 ++ paragraph15
abbrev address (inMarket atHome : Bool) : Nat := if atHome then 2 else if inMarket then 1 else 0
abbrev partingBlessing (partingScholars inPumbedita : Bool) : Bool := partingScholars && inPumbedita

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 21).take 1 = ["רבה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 7 = ["מצאו", "בשוק", "לכהן", "גדול", "אומר", "לו", "אישי"]) ∧
    (address true false = 1 ∧ address m true = 2) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 6 = ["מחיה", "חיים", "יתן", "לך", "חיים", "ארוכים"]) ∧
    (partingBlessing true true = true ∧ partingBlessing true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReportToTheHighPriest
