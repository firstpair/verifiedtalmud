import VerifiedTalmud.Catalog
/-! 48b:12–13. The flags mark that she is before the minimum age and that she is past the age of majority. Before or after, women examine; within the year between, they do not. The flags mark that she reached her years and that the question is ḥalitza. Rava’s presumption ends refusal, but ḥalitza still needs an examination. -/
namespace Talmud.ExaminationAfterTheAge
open Catalog

def paragraph12 : List String := ["אמר", "מר", "רבי", "יהודה", "אומר", "לפני", "הפרק", "ולאחר", "הפרק", "נשים", "בודקות", "אותן", "בשלמא", "לפני", "הפרק", "בעי", "בדיקה", "דאי", "משתכחי", "לאחר", "הפרק", "שומא", "נינהו"]
def paragraph13 : List String := ["אלא", "לאחר", "הפרק", "למה", "לי", "בדיקה", "והאמר", "רבא", "קטנה", "שהגיעה", "לכלל", "שנותיה", "אינה", "צריכה", "בדיקה", "חזקה", "הביאה", "סימנין", "כי", "אמר", "רבא", "חזקה", "למיאון", "אבל", "לחליצה", "בעיא", "בדיקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev womenExamine (beforeAge afterAge : Bool) : Bool := beforeAge || afterAge
abbrev needsExam (reachedAge forHalitza : Bool) : Bool := !reachedAge || forHalitza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 5 = ["אמר", "מר", "רבי", "יהודה", "אומר"]) else
  if p = «rava» then decide ((words.drop 29).take 3 = ["והאמר", "רבא", "קטנה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["לפני", "הפרק", "ולאחר", "הפרק", "נשים", "בודקות", "אותן"]) ∧
    (womenExamine false false = false ∧ womenExamine true a = true ∧ womenExamine b true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 6 = ["חזקה", "למיאון", "אבל", "לחליצה", "בעיא", "בדיקה"]) ∧
    (needsExam true false = false ∧ needsExam true true = true ∧ needsExam false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ExaminationAfterTheAge
