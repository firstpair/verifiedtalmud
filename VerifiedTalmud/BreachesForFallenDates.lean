import VerifiedTalmud.Catalog
/-! 56b:3–6. In Ulla’s report from Rabbi Shimon ben Lakish the dispute concerns dates on the broom branches; dates among the lower fronds are permitted by all. The flags mark Ulla’s version, dates on broom branches, and the view of the people of Jericho. In Ravin’s report the dispute concerns dates among the fronds; dates on the broom branches are forbidden by all, lest one climb and pick. -/
namespace Talmud.BreachesForFallenDates
open Catalog

def paragraph3 : List String := ["ופורצין", "פרצות:", "אמר", "עולא", "א\"ר", "שמעון", "בן", "לקיש", "מחלוקת", "בשל", "מכבדות", "דרבנן", "סברי", "גזרינן", "שמא", "יעלה", "ויתלוש", "ואנשי", "יריחו", "סברי", "לא", "גזרינן", "שמא", "יעלה", "ויתלוש", "אבל", "בשל", "בין", "הכיפין", "דברי", "הכל", "מותר"]
def paragraph4 : List String := ["א\"ל", "רבא", "והא", "מוקצות", "נינהו", "וכי", "תימא", "הואיל", "דחזי", "לעורבין", "השתא", "מוכן", "לאדם", "לא", "הוי", "מוכן", "לכלבים", "דתנן", "ר'", "יהודה", "אומר", "אם", "לא", "היתה", "נבילה", "מע\"ש", "אסורה", "לפי", "שאינה", "מן", "המוכן", "מוכן", "לעורבים", "הוי", "מוכן", "לאדם"]
def paragraph5 : List String := ["א\"ל", "אין", "מוכן", "לאדם", "לא", "הוי", "מוכן", "לכלבים", "דכל", "מידי", "דחזי", "לאיניש", "לא", "מקצה", "ליה", "מדעתיה", "מוכן", "לעורבים", "הוי", "מוכן", "לאדם", "כל", "מידי", "דחזי", "לאיניש", "דעתיה", "עלויה"]
def paragraph6 : List String := ["כי", "אתא", "רבין", "א\"ר", "שמעון", "בן", "לקיש", "מחלוקת", "בשל", "בין", "כיפין", "דרבנן", "סברי", "מוכן", "לעורבים", "לא", "הוי", "מוכן", "לאדם", "ואנשי", "יריחו", "סברי", "מוכן", "לעורבים", "הוי", "מוכן", "לאדם", "אבל", "בשל", "מכבדות", "דברי", "הכל", "אסור", "גזרינן", "שמא", "יעלה", "ויתלוש:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev permittedFruit (ullaVersion onBroomBranches jerichoView : Bool) : Bool := if ullaVersion then (if onBroomBranches then jerichoView else true) else (if onBroomBranches then false else jerichoView)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 1 = ["עולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rava» then decide ((words.drop 33).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 51).take 1 = ["יהודה"]) else
  if p = «ravin» then decide ((words.drop 97).take 1 = ["רבין"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 25).take 7 = ["אבל", "בשל", "בין", "הכיפין", "דברי", "הכל", "מותר"]) ∧
    (permittedFruit true false j = true ∧ permittedFruit true true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 122).take 6 = ["אבל", "בשל", "מכבדות", "דברי", "הכל", "אסור"]) ∧
    (permittedFruit false true j = false ∧ permittedFruit false false j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BreachesForFallenDates
