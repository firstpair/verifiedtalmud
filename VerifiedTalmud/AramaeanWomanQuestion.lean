import VerifiedTalmud.Catalog
/-! 81b:20. Zealots. Rav Kahana of Rav. -/
namespace Talmud.AramaeanWomanQuestion
open Catalog

def words : List String := ["והבועל", "ארמית:", "בעא", "מיניה", "רב", "כהנא", "מרב"]

abbrev asked4615 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["והבועל", "ארמית:"]) ∧
    (asked4615 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["בעא", "מיניה", "רב", "כהנא", "מרב"]) ∧
    (asked4615 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AramaeanWomanQuestion
