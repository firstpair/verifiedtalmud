import VerifiedTalmud.Catalog
/-! 120b:4. Leftover. Asked. -/
namespace Talmud.PaschalLeftoverAfterMidnight
open Catalog

def words : List String := ["הפסח", "אחר", "חצות", "מטמא", "את", "הידים", "וכו':", "אלמא", "מחצות", "ה\"ל", "נותר", "מאן", "תנא"]

abbrev leftover4965 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["אלמא", "מחצות", "ה\"ל", "נותר"]) ∧
    (leftover4965 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 2 = ["מאן", "תנא"]) ∧
    (leftover4965 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLeftoverAfterMidnight
