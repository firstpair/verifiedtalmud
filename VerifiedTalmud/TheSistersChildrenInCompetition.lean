import VerifiedTalmud.Catalog
/-! 113a:9. Read the exclusion with Rav Sheshet’s clarification on 113b. In this branch the sister’s sons take precedence over her daughters. Assume this branch inherits. Removing the competing sons changes the outcome for the daughters. -/
namespace Talmud.TheSistersChildrenInCompetition
open Catalog

def words : List String := ["ובני", "אחות:", "תנא", "בני", "אחות", "ולא", "בנות", "אחות"]

abbrev daughter533 (sons daughters : Bool) := daughters && !sons

theorem textualCase (s : Bool) :
    ((words.drop 2).take 6 = ["תנא", "בני", "אחות", "ולא", "בנות", "אחות"]) ∧
    (daughter533 s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 3).take 5 = ["בני", "אחות", "ולא", "בנות", "אחות"]) ∧
    (daughter533 false true = true ∧ daughter533 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSistersChildrenInCompetition
