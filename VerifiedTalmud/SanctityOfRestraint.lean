import VerifiedTalmud.Catalog
/-! 20a:15. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SanctityOfRestraint
open Catalog

def words : List String := ["איסור", "קדושה", "שניות", "מדברי", "סופרים", "ואמאי", "קרי", "ליה", "איסור", "קדוש'", "אמר", "אביי", "כל", "המקיים", "דברי", "חכמים", "נקרא", "קדוש", "א\"ל", "רבא", "וכל", "שאינו", "מקיים", "דברי", "חכמים", "קדוש", "הוא", "דלא", "מיקרי", "רשע", "נמי", "לא", "מיקרי", "אלא", "אמר", "רבא", "קדש", "עצמך", "במותר", "לך:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rava» then atWords ["רבא"] else
  []

theorem challenge :
    witness «abaye» = [11] ∧
    witness «rava» = [19, 35] ∧
    atWords ["דברי", "חכמים"] = [14, 23] ∧
    atWords ["וכל", "שאינו", "מקיים"] = [20] := by decide

theorem alternative :
    witness «abaye» = [11] ∧
    witness «rava» = [19, 35] ∧
    atWords ["נקרא", "קדוש"] = [16] ∧
    atWords ["אלא", "אמר", "רבא"] = [33] ∧
    atWords ["קדש", "עצמך", "במותר", "לך:"] = [36] := by decide

end Talmud.SanctityOfRestraint
