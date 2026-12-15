import VerifiedTalmud.Catalog
/-! 4b:1. Isolate the two challenges described by the passage. A matching addition presents the joint claim without depending on the visibility of peeling. The reply says peeling is recognizable. With only removal at issue that premise defeats the proposed appearance of common ownership. -/
namespace Talmud.TheWallMarkAndVisibleRemoval
open Catalog

def words : List String := ["נשעייה", "באמתא", "מלבר", "וניעבד", "מלגיו", "עביד", "חבריה", "מלבר", "ואמר", "דידי", "ודידיה", "הוא", "אי", "הכי", "השתא", "נמי", "דקפיל", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "קילופא", "מידע", "ידיע"]

abbrev passes73 (added removed visible : Bool) := added || (removed && !visible)

theorem textualCase (v : Bool) :
    ((words.drop 3).take 9 = ["וניעבד", "מלגיו", "עביד", "חבריה", "מלבר", "ואמר", "דידי", "ודידיה", "הוא"]) ∧
    (passes73 true false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 16).take 10 = ["דקפיל", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "קילופא", "מידע", "ידיע"]) ∧
    (passes73 false true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheWallMarkAndVisibleRemoval
