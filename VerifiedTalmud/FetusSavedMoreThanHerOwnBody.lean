import VerifiedTalmud.Catalog
/-! 73a:9. The flags mark a piece of the fetus and a piece of the mother’s own body. One who cuts from the fetus inside her may eat it. A piece of her own spleen or kidneys is forbidden; so slaughter protects what is not her body more than her body. -/
namespace Talmud.FetusSavedMoreThanHerOwnBody
open Catalog

def words : List String := ["אמרו", "לו", "הרבה", "מצלת", "על", "שאינו", "גופה", "יותר", "מגופה", "שהרי", "שנינו", "חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]

abbrev permitted (fromFetus fromOwnBody : Bool) : Bool := fromFetus && !fromOwnBody

theorem textualCase (b : Bool) :
    ((words.drop 11).take 6 = ["חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה"]) ∧
    (permitted true false = true ∧ permitted false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    ((words.drop 17).take 6 = ["מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]) ∧
    (permitted f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FetusSavedMoreThanHerOwnBody
