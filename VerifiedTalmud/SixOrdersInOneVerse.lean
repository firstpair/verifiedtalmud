import VerifiedTalmud.Catalog
/-! 31a:10. Faith is Zeraim, times Moed, strength Nashim, salvation Nezikin, wisdom Kodashim, knowledge Teharot. Numbering the six words in order, each names one order and there is no seventh. Even so, “the fear of the Lord is his treasure”. The flags mark Torah learning and fear of Heaven; learning without fear of Heaven is not his treasure. ר"ל is read as Reish Lakish. -/
namespace Talmud.SixOrdersInOneVerse
open Catalog

def words : List String := ["אמר", "ר\"ל", "מאי", "דכתיב", "(ישעיהו", "לג,", "ו)", "והיה", "אמונת", "עתיך", "חוסן", "ישועות", "חכמת", "ודעת", "וגו'", "אמונת", "זה", "סדר", "זרעים", "עתיך", "זה", "סדר", "מועד", "חוסן", "זה", "סדר", "נשים", "ישועות", "זה", "סדר", "נזיקין", "חכמת", "זה", "סדר", "קדשים", "ודעת", "זה", "סדר", "טהרות", "ואפ\"ה", "(ישעיהו", "לג,", "ו)", "יראת", "ה'", "היא", "אוצרו"]

abbrev namesOrder (word : Nat) : Bool := decide (1 ≤ word ∧ word ≤ 6)
abbrev treasured (torah fear : Bool) : Bool := torah && fear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["אמונת", "זה", "סדר", "זרעים"]) ∧
    (namesOrder 1 = true ∧ namesOrder 6 = true ∧ namesOrder 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 2 = ["היא", "אוצרו"]) ∧
    (treasured true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SixOrdersInOneVerse
