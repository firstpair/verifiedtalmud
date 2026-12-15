import VerifiedTalmud.Catalog
/-! 17b:18. Separate the quoted verbs of movement from the suggestion about entering the Temple. The paragraph boundary falls at the Temple designation. No decision is attributed to this question fragment. -/
namespace Talmud.TakingAndComingAsTheStartOfAQuestion
open Catalog

def words : List String := ["אמר", "מר", "תשא", "ובאת", "יכול", "יכניסנו", "לבית", "הבחירה"]

abbrev proposal67 := words.drop (words.idxOf "יכול" + 1)

theorem textualCase  :
    ((words.drop 0).take 8 = ["אמר", "מר", "תשא", "ובאת", "יכול", "יכניסנו", "לבית", "הבחירה"]) ∧
    ((words.take (words.idxOf "יכול")).reverse.take 2 = ["ובאת","תשא"] ∧ proposal67 = ["יכניסנו","לבית","הבחירה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["יכול", "יכניסנו", "לבית", "הבחירה"]) ∧
    (words.count "יכול" = 1 ∧ words.idxOf "יכול" + 4 = words.length ∧ words.getLast? = some "הבחירה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakingAndComingAsTheStartOfAQuestion
