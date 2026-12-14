import VerifiedTalmud.Catalog
/-! 63b:4. The first flag means the first sage ruled stringently, the second that his colleagues did. A stricter second ruling is always allowed. The third flag means people would otherwise be drawn after him. The teaching cited forbids a colleague to permit what a sage forbade; the answer allows it only for that reason. -/
namespace Talmud.ReturnTheTent
open Catalog

def words : List String := ["בשלמא", "הוא", "מטהר", "והם", "מטמאין", "לחומרא", "אלא", "הוא", "מטמא", "והם", "מטהרין", "היכי", "הוי", "והא", "תניא", "חכם", "שטמא", "אין", "חברו", "רשאי", "לטהר", "אסר", "אין", "חברו", "רשאי", "להתיר", "קסברי", "כי", "היכי", "דלא", "נגררו", "בתריה:"]

abbrev mayOverrule (firstStrict secondStrict drawsFollowers : Bool) := secondStrict || !firstStrict || drawsFollowers

theorem textualCase (f d : Bool) :
    ((words.drop 1).take 5 = ["הוא", "מטהר", "והם", "מטמאין", "לחומרא"]) ∧
    (mayOverrule f true d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 27).take 5 = ["כי", "היכי", "דלא", "נגררו", "בתריה:"]) ∧
    (mayOverrule true false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReturnTheTent
