import VerifiedTalmud.Catalog
/-! 42b:13–14. The flags mark that she stood trial and that she then matured and died. Payments whose origin is a fine are excluded whether or not there was a trial. -/
namespace Talmud.FatherInheritsTheFine
open Catalog

def paragraph13 : List String := ["אמר", "רבא", "כי", "איצטריך", "וכחש", "כגון", "שעמדה", "בדין", "ובגרה", "ומתה", "דהתם", "כי", "קא", "ירית", "אביה", "מינה", "דידה", "קא", "ירית"]
def paragraph14 : List String := ["אי", "הכי", "יצאו", "אלו", "שהן", "קנס", "ממון", "הוא", "אמר", "רב", "נחמן", "בר", "יצחק", "יצאו", "אלו", "שעיקרן", "קנס"]

def words : List String := paragraph13 ++ paragraph14
abbrev fatherInherits (stoodTrial maturedThenDied : Bool) : Bool := stoodTrial && maturedThenDied
abbrev exemptFromOath (originallyFine stoodTrial : Bool) : Bool := originallyFine || (stoodTrial && originallyFine)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 29).take 1 = ["נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["כגון", "שעמדה", "בדין", "ובגרה", "ומתה"]) ∧
    (fatherInherits true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 32).take 4 = ["יצאו", "אלו", "שעיקרן", "קנס"]) ∧
    (exemptFromOath f s = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.FatherInheritsTheFine
