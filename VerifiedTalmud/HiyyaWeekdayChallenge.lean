import VerifiedTalmud.Catalog
/-! 35b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HiyyaWeekdayChallenge
open Catalog

def words : List String := ["א\"ל", "רב", "חייא", "לרבא", "ולתנא", "דבי", "חזקיה", "דאמר", "מכה", "אדם", "ומכה", "בהמה", "ממאי", "דבחול", "כתיב", "וליכא", "לאיפלוגי", "דלמא", "בשבת", "כתיב", "דבבהמה", "גופה", "איכא", "לאיפלוגי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["לרבא"] else
  []

theorem premise :
    witness «rava» = [3] ∧
    atWords ["ולתנא", "דבי", "חזקיה"] = [4] ∧
    atWords ["ממאי", "דבחול", "כתיב"] = [12] := by decide

theorem analysis :
    witness «rava» = [3] ∧
    atWords ["דלמא", "בשבת", "כתיב"] = [17] ∧
    atWords ["דבבהמה", "גופה", "איכא", "לאיפלוגי"] = [20] := by decide

end Talmud.HiyyaWeekdayChallenge
