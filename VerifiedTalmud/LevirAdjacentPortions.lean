import VerifiedTalmud.Catalog
/-! 12b:10. A true value means the levir receives his two portions along one boundary, as a firstborn does. Rava reads the verse as likening the levir’s status to a firstborn but not his manner of division. -/
namespace Talmud.LevirAdjacentPortions
open Catalog

def words : List String := ["אמר", "אביי", "היא", "היא", "מאי", "טעמא", "בכור", "קרייה", "רחמנא", "רבא", "אמר", "אמר", "קרא", "(דברים", "כה,", "ו)", "והיה", "הבכור", "הוייתו", "כבכור", "ואין", "חלוקתו", "כבכור"]

abbrev adjacent (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "היא", "היא"]) ∧
    (adjacent «abaye» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["הוייתו", "כבכור", "ואין", "חלוקתו", "כבכור"]) ∧
    (adjacent «rava» = false ∧ adjacent «abaye» ≠ adjacent «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirAdjacentPortions
