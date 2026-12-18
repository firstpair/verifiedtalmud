import VerifiedTalmud.Catalog
/-! 42a:14. True denotes capital cases and false monetary cases. Preserve the wording before the discussion of its meaning at 42a:15. Compare the baraita as transmitted with interchanging the two case labels. This tests the effect of the proposed emendation without settling the interpretation of aged. -/
namespace Talmud.TheFormulaOfAnAgedJudgment
open Catalog

def words : List String := ["ת\"ר", "אומר", "בדיני", "ממונות", "נזדקן", "הדין", "ואין", "אומר", "בדיני", "נפשות", "נזדקן", "הדין"]

abbrev formula1536 (reverse capital : Bool) := reverse == capital

theorem textualCase (c : Bool) :
    ((words.drop 1).take 11 = ["אומר", "בדיני", "ממונות", "נזדקן", "הדין", "ואין", "אומר", "בדיני", "נפשות", "נזדקן", "הדין"]) ∧
    (formula1536 false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 2).take 4 = ["בדיני", "ממונות", "נזדקן", "הדין"] ∧
     (words.drop 8).take 4 = ["בדיני", "נפשות", "נזדקן", "הדין"]) ∧
    (formula1536 true c ≠ formula1536 false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheFormulaOfAnAgedJudgment
