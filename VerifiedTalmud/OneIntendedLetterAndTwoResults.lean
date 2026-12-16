import VerifiedTalmud.Catalog
/-! 104b:11. The clause continues on 105a with two resulting letters. Hold the single-letter intention fixed throughout. Completion in this comparison depends on whether required crowns are still missing. The continuation reconciles liability for two complete letters with exemption where ornamentation is still required. Only the completion criterion in these cases is modeled. -/
namespace Talmud.OneIntendedLetterAndTwoResults
open Catalog

def words : List String := ["תנא", "נתכוין", "לכתוב", "אות", "אחת"]

abbrev finished867 (produced : Nat) (missingCrowns : Bool) := 2 ≤ produced ∧ missingCrowns = false

theorem textualCase (missing : Bool) :
    ((words.drop 0).take 5 = ["תנא", "נתכוין", "לכתוב", "אות", "אחת"]) ∧
    (finished867 2 missing ↔ missing = false) := by
  refine ⟨by decide, ?_⟩
  cases missing <;> decide

theorem consequence  :
    ((words.drop 1).take 4 = ["נתכוין", "לכתוב", "אות", "אחת"]) ∧
    (finished867 2 false ∧ ¬ finished867 2 true ∧ ¬ finished867 1 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneIntendedLetterAndTwoResults
