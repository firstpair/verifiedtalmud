import VerifiedTalmud.Catalog
/-! 87a:11. Fix an eligible item. Starting with contact with the altar alone, the additional reading of et covers contact with the ramp even without contact with the altar. The independent text for service vessels reaches the case of vessel contact without either of the earlier contacts. -/
namespace Talmud.ThreeSourcesForSanctificationByContact
open Catalog

def words : List String := ["כשם", "שהמזבח", "מקדש", "כו':", "תנו", "רבנן", "(שמות", "כט,", "לז)", "הנוגע", "במזבח", "אין", "לי", "אלא", "מזבח", "כבש", "מנין", "ת\"ל", "את", "המזבח", "כלי", "שרת", "מניין", "ת\"ל", "(שמות", "ל,", "כט)", "כל", "הנוגע", "בהם", "יקדש"]

abbrev scope982 (altar ramp vessel includeRamp includeVessel : Bool) := altar || (ramp && includeRamp) || (vessel && includeVessel)

theorem textualCase (a r v : Bool) :
    ((words.drop 9).take 11 = ["הנוגע", "במזבח", "אין", "לי", "אלא", "מזבח", "כבש", "מנין", "ת\"ל", "את", "המזבח"]) ∧
    (scope982 a r v true false ≠ scope982 a r v false false ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> cases v <;> decide

theorem consequence (a r v : Bool) :
    ((words.drop 20).take 4 = ["כלי", "שרת", "מניין", "ת\"ל"] ∧
     (words.drop 27).take 4 = ["כל", "הנוגע", "בהם", "יקדש"]) ∧
    (scope982 a r v true true ≠ scope982 a r v true false ↔ a = false ∧ r = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> cases v <;> decide

end Talmud.ThreeSourcesForSanctificationByContact
