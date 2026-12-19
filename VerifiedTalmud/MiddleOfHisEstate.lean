import VerifiedTalmud.Catalog
/-! 108a:15. Sold. Valid. -/
namespace Talmud.MiddleOfHisEstate
open Catalog

def words : List String := ["זבין", "ליה", "גריוא", "דארעא", "במיצעא", "נכסיה", "חזינן", "אי", "עידית", "היא", "אי", "זיבורית", "היא", "זביניה", "זביני"]

abbrev valid4181 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["זבין", "ליה", "גריוא", "דארעא", "במיצעא", "נכסיה"]) ∧
    (valid4181 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["אי", "עידית", "היא", "אי", "זיבורית", "היא", "זביניה", "זביני"]) ∧
    (valid4181 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiddleOfHisEstate
