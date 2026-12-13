import VerifiedTalmud.Catalog
/-! 45b:11–12. Compare the enabling offering with consecration in a vessel. Only the timing condition in the passage is modeled. Keep the state of the enabling offering fixed while varying the vessel condition. -/
namespace Talmud.EligibilityPrerequisiteSwitch
open Catalog

def paragraph11 : List String := ["יכול", "מיד", "ת\"ל", "(ויקרא", "כב,", "ג)", "יקרב", "אמר", "ר\"א", "וכי", "יש", "נוגע", "שהוא", "חייב"]
def paragraph12 : List String := ["אלא", "מה", "ת\"ל", "יקרב", "בהוכשר", "[בשר]", "ליקרב", "הכתוב", "מדבר", "הא", "כיצד", "יש", "לו", "מתירין", "משיקרבו", "מתירין", "אין", "לו", "מתירין", "משיקדש", "בכלי"]

def words : List String := paragraph11 ++ paragraph12
abbrev ready (requiresOther offered vessel : Bool) := if requiresOther then offered else vessel

theorem textualCase (o v : Bool) :
    ((words.drop 25).take 5 = ["יש", "לו", "מתירין", "משיקרבו", "מתירין"] ∧
     (words.drop 30).take 5 = ["אין", "לו", "מתירין", "משיקדש", "בכלי"]) ∧
    (ready true o v ≠ ready false o v ↔ o ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

theorem consequence (r o : Bool) :
    ((words.drop 18).take 3 = ["בהוכשר", "[בשר]", "ליקרב"] ∧
     (words.drop 33).take 2 = ["משיקדש", "בכלי"]) ∧
    (ready r o true ≠ ready r o false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.EligibilityPrerequisiteSwitch
