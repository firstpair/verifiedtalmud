import VerifiedTalmud.Catalog
/-! 33a:9. Count the five source phrases as written, ending before the separate clause about tiles. The second follows the direct object marker rather than the preposition. Compare the two syntactic contexts. -/
namespace Talmud.TilesInTwoFestivalClauses
open Catalog

def words : List String := ["אין", "מוציאין", "את", "האור", "לא", "מן", "העצים", "ולא", "מן", "האבנים", "ולא", "מן", "העפר", "ולא", "מן", "הרעפים", "ולא", "מן", "המים", "ואין", "מלבנין", "את", "הרעפים", "לצלות", "בהן:"]

abbrev mentions (xs : List String) := xs.count "הרעפים"
abbrev firstClause := words.take 19

theorem textualCase  :
    ((words.drop 4).take 3 = ["לא", "מן", "העצים"] ∧
     (words.drop 13).take 6 = ["ולא", "מן", "הרעפים", "ולא", "מן", "המים"]) ∧
    (firstClause.count "מן" = 5 ∧ mentions firstClause = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["ולא", "מן", "הרעפים"] ∧
     (words.drop 19).take 6 = ["ואין", "מלבנין", "את", "הרעפים", "לצלות", "בהן:"]) ∧
    (mentions words = 2 ∧ (words.drop 19).count "את" = 1 ∧ (words.drop 19).count "מן" = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TilesInTwoFestivalClauses
