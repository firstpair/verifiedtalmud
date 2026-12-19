import VerifiedTalmud.Catalog
/-! 63a:7. No agency. Mistaken. -/
namespace Talmud.NoAgencyForMinor
open Catalog

def words : List String := ["הכי", "השתא", "התם", "אדם", "יודע", "שאין", "שליחות", "לקטן", "וגמר", "ונתן", "לה", "לשום", "הולכה", "דידיה", "הכא", "טעי"]

abbrev mistaken5422 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["אדם", "יודע", "שאין", "שליחות", "לקטן"]) ∧
    (mistaken5422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["הכא", "טעי"]) ∧
    (mistaken5422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAgencyForMinor
