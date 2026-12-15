import VerifiedTalmud.Catalog
/-! 72a:16–17. The flag distinguishes definite from uncertain status in the baraita. Use only Rava’s interpretation of the later clause in this comparison. -/
namespace Talmud.TwoReadingsOfTheLaterTumtumClause
open Catalog

def paragraph16 : List String := ["ת\"ש", "טומטום", "אינו", "אוכל", "לא", "בתרומה", "ולא", "בקדשים", "בשלמא", "לאביי", "תנא", "רישא", "ערל", "ודאי", "וקתני", "סיפא", "ספק", "ערל"]
def paragraph17 : List String := ["אלא", "לרבא", "טומטום", "דסיפא", "ל\"ל", "מאי", "טומטום", "ערל"]

def words : List String := paragraph16 ++ paragraph17
abbrev abayeDefinite (later : Bool) := !later
abbrev ravaLaterDefinite := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["לרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 10 = ["בשלמא", "לאביי", "תנא", "רישא", "ערל", "ודאי", "וקתני", "סיפא", "ספק", "ערל"]) ∧
    (abayeDefinite l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 8 = ["אלא", "לרבא", "טומטום", "דסיפא", "ל\"ל", "מאי", "טומטום", "ערל"]) ∧
    (ravaLaterDefinite = true ∧ abayeDefinite true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheLaterTumtumClause
