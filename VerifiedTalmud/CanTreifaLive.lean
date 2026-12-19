import VerifiedTalmud.Catalog
/-! 3a:14. The flag says whether the treifa view. A treifa lives. -/
namespace Talmud.CanTreifaLive
open Catalog

def words : List String := ["במאי", "קמיפלגי", "בטריפה", "חיה", "למאן", "דאמר", "דבר", "שעושה", "אותו", "טריפה", "קסבר", "טריפה", "אינה", "חיה", "ולמאן", "דאמר", "דבר", "שעושה", "אותו", "נבלה", "אבל", "טריפה", "חיה"]

abbrev lives3839 (treifaView : Bool) : Bool := !treifaView

theorem textualCase  :
    ((words.drop 10).take 4 = ["קסבר", "טריפה", "אינה", "חיה"]) ∧
    (lives3839 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["אבל", "טריפה", "חיה"]) ∧
    (lives3839 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanTreifaLive
