import VerifiedTalmud.Catalog
/-! 66b:20. Jerusalem notables. Ten. -/
namespace Talmud.TenBoothsToTheCliff
open Catalog

def words : List String := ["מתני׳", "מיקירי", "ירושלים", "היו", "מלוין", "אותו", "עד", "סוכה", "הראשונה", "עשר", "סוכות", "מירושלים", "ועד", "צוק"]

abbrev booths3796 : Nat := 10

theorem textualCase  :
    ((words.drop 1).take 5 = ["מיקירי", "ירושלים", "היו", "מלוין", "אותו"]) ∧
    (booths3796 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["עשר", "סוכות", "מירושלים", "ועד", "צוק"]) ∧
    (booths3796 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenBoothsToTheCliff
