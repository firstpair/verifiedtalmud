import VerifiedTalmud.Catalog
/-! 46b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TermsOfDistress
open Catalog

def words : List String := ["אמר", "ר'", "מאיר", "כו':", "מאי", "משמע", "אמר", "אביי", "כמאן", "דאמר", "קל", "לית", "אמר", "ליה", "רבא", "א\"כ", "כבד", "עלי", "ראשי", "כבד", "עלי", "זרועי", "מיבעי", "ליה", "אלא", "אמר", "רבא", "כמאן", "דאמר", "קיל", "לי", "עלמא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-meir» then atWords ["מאיר"] else
  if p = «abaye» then atWords ["אביי"] else
  if p = «rava» then atWords ["רבא"] else
  []

theorem weight :
    witness «rabbi-meir» = [2] ∧
    witness «abaye» = [7] ∧
    witness «rava» = [14, 26] ∧
    atWords ["קל", "לית"] = [10] ∧
    atWords ["כבד", "עלי"] = [16, 19] := by decide

theorem glosses :
    witness «abaye» = [7] ∧
    witness «rava» = [14, 26] ∧
    atWords ["כמאן", "דאמר"] = [8, 27] ∧
    atWords ["קיל", "לי", "עלמא"] = [29] := by decide

end Talmud.TermsOfDistress
