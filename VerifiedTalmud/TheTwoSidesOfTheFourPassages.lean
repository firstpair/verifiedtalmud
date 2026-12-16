import VerifiedTalmud.Catalog
/-! 34b:9. Numbering in the order recited here, the two Exodus passages occupy the right. No observer orientation is inferred. Three and four denote Shema and the passage beginning If you listen. Combining the two lists accounts for all four exactly once. -/
namespace Talmud.TheTwoSidesOfTheFourPassages
open Catalog

def words : List String := ["ת\"ר", "כיצד", "סדרן", "קדש", "לי", "והי'", "כי", "יביאך", "מימין", "שמע", "והי'", "אם", "שמוע", "משמאל"]

abbrev right712 : List Nat := [1,2]
abbrev left712 : List Nat := [3,4]

theorem textualCase  :
    ((words.drop 3).take 6 = ["קדש", "לי", "והי'", "כי", "יביאך", "מימין"]) ∧
    (right712.length = 2 ∧ 1 ∈ right712 ∧ 2 ∈ right712) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["שמע", "והי'", "אם", "שמוע", "משמאל"]) ∧
    (left712 = [3,4] ∧ right712 ++ left712 = [1,2,3,4] ∧ (right712 ++ left712).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoSidesOfTheFourPassages
