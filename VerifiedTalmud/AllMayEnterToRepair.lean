import VerifiedTalmud.Catalog
/-! 105a:4. Order: 0 priests, 1 Levites, 2 Israelites. Levites, then Israelites. -/
namespace Talmud.AllMayEnterToRepair
open Catalog

def words : List String := ["תנו", "רבנן", "הכל", "נכנסין", "בהיכל", "לבנות", "לתקן", "ולהוציא", "את", "הטומאה", "ומצוה", "בכהנים", "אם", "אין", "שם", "כהנים", "נכנסין", "לוים", "אין", "שם", "לוים", "נכנסין", "ישראלים", "ואידי", "ואידי", "טהורין", "אין", "טמאין", "לא"]

abbrev enters2671 (priests levites : Bool) : Nat := if priests then 0 else if levites then 1 else 2

theorem textualCase  :
    ((words.drop 2).take 10 = ["הכל", "נכנסין", "בהיכל", "לבנות", "לתקן", "ולהוציא", "את", "הטומאה", "ומצוה", "בכהנים"]) ∧
    (enters2671 true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 11 = ["אם", "אין", "שם", "כהנים", "נכנסין", "לוים", "אין", "שם", "לוים", "נכנסין", "ישראלים"]) ∧
    (enters2671 false true = 1 ∧ enters2671 false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllMayEnterToRepair
