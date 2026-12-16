import VerifiedTalmud.Catalog
/-! 27b:11. The first field records liability for the misuse offering in this case. The second field records permission at the outset. The baraita rejects the suggested permission to redirect the funds to another sin. -/
namespace Talmud.MisuseAndProspectivePermission
open Catalog

def words : List String := ["אבל", "מעות", "כיון", "דאי", "משני", "מעיל", "ומייתי", "קרבן", "מעילה", "אימא", "בתחלה", "נמי", "מייתי", "קמ\"ל:"]

abbrev money138 (diverted : Bool) := (diverted, false)

theorem textualCase  :
    ((words.drop 0).take 9 = ["אבל", "מעות", "כיון", "דאי", "משני", "מעיל", "ומייתי", "קרבן", "מעילה"]) ∧
    ((money138 true).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 9).take 5 = ["אימא", "בתחלה", "נמי", "מייתי", "קמ\"ל:"]) ∧
    ((money138 d).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MisuseAndProspectivePermission
