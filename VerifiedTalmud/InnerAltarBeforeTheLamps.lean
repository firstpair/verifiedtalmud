import VerifiedTalmud.Catalog
/-! 33a:11–12. The first flag marks Rabbi Yirmeya’s reason, that the logs belong to the category of wood, the second Ravina’s, that once the priest began the arrangement he completes it. Either reason suffices; Rav Ashi gives a third. Ravina here is Rav Ashi’s colleague, taken as ravina-(i). Rava follows Reish Lakish: one does not pass over a mitzva one encounters. Abaye says he learned the order by tradition. The first flag marks that the task is met first, the second that it is a mitzva. -/
namespace Talmud.InnerAltarBeforeTheLamps
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "ירמיה", "שום", "עצים", "רבינא", "אמר", "הואיל", "והתחיל", "במערכה", "גומר", "רב", "אשי", "אמר", "אי", "לא", "משכח", "עצים", "למערכה", "שניה", "מי", "לא", "מעייל", "ממערכה", "גדולה"]
def paragraph12 : List String := ["ודישון", "מזבח", "הפנימי", "קודם", "להטבת", "חמש", "נרות", "מאי", "טעמא", "אמר", "אביי", "גמרא", "גמירנא", "סברא", "לא", "ידענא", "ורבא", "אמר", "כריש", "לקיש", "דאמר", "ריש", "לקיש", "אין", "מעבירין", "על", "המצות"]

def words : List String := paragraph11 ++ paragraph12
abbrev logsFirst (woodCategory begunArrangement : Bool) : Bool := woodCategory || begunArrangement
abbrev mayPassOver (encountered isMitzva : Bool) : Bool := !(encountered && isMitzva)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "ירמיה"]) else
  if p = «ravina-(i)» then decide ((words.drop 5).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["רב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 34).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 41).take 1 = ["ורבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 45).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 4 = ["הואיל", "והתחיל", "במערכה", "גומר"]) ∧
    (logsFirst w true = true ∧ logsFirst true b = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 48).take 4 = ["אין", "מעבירין", "על", "המצות"]) ∧
    (mayPassOver true true = false ∧ mayPassOver false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.InnerAltarBeforeTheLamps
