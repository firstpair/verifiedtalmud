import VerifiedTalmud.Catalog
/-! 69a:15. The first flag marks the scroll passing through lesser officials before the High Priest, the second that this is done for his honor. Taken alone, it seems to honor a student before the master. Abaye says the whole procession is for the High Priest’s honor, so nothing follows about honoring a student. -/
namespace Talmud.TorahScrollPassedToTheHighPriest
open Catalog

def words : List String := ["חזן", "הכנסת", "נוטל", "ספר", "תורה", "ש\"מ", "חולקין", "כבוד", "לתלמיד", "במקום", "הרב", "אמר", "אביי", "כולה", "משום", "כבודו", "דכ\"ג", "היא"]

abbrev honorsStudentBeforeMaster (passesThroughLower forHighPriestHonor : Bool) : Bool := passesThroughLower && !forHighPriestHonor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["ש\"מ", "חולקין", "כבוד", "לתלמיד", "במקום", "הרב"]) ∧
    (honorsStudentBeforeMaster true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["כולה", "משום", "כבודו", "דכ\"ג", "היא"]) ∧
    (honorsStudentBeforeMaster p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TorahScrollPassedToTheHighPriest
