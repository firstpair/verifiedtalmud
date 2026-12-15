import VerifiedTalmud.Catalog
/-! 42b:1. Assume the husband gives nothing and reluctance prevents filing. Model only the two routes discussed. Hold provision by the husband and the potential success of a claim fixed. -/
namespace Talmud.SupportAndReluctanceToLitigate
open Catalog

def words : List String := ["דלמא", "איעברה", "ומעכר", "חלבה", "וקטלה", "ליה", "אי", "הכי", "דידיה", "נמי", "דידיה", "ממסמסא", "ליה", "בביצים", "וחלב", "דידה", "נמי", "ממסמסא", "ליה", "בבצים", "וחלב", "לא", "יהב", "לה", "בעל", "וליתבעיניה", "ליורשים", "אמר", "אביי", "אשה", "בושה", "לבא", "לבית", "דין", "והורגת", "את", "בנה:"]

abbrev supplied (husband claim succeeds : Bool) := husband || (claim && succeeds)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 6 = ["לא", "יהב", "לה", "בעל", "וליתבעיניה", "ליורשים"] ∧
     (words.drop 27).take 7 = ["אמר", "אביי", "אשה", "בושה", "לבא", "לבית", "דין"]) ∧
    (supplied false false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 2 = ["וליתבעיניה", "ליורשים"] ∧
     (words.drop 29).take 5 = ["אשה", "בושה", "לבא", "לבית", "דין"]) ∧
    (supplied h true s ≠ supplied h false s ↔ h = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.SupportAndReluctanceToLitigate
