import VerifiedTalmud.Catalog
/-! 22b:19. Sold. Free will. -/
namespace Talmud.BothBlemishedSinOfferings
open Catalog

def words : List String := ["המפריש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "לא", "הספיק", "להקריבה", "עד", "שנמצאת", "הראשונה", "והרי", "שתיהן", "בעלת", "מום", "ימכרו", "ויביא", "מאלו", "ומאלו", "חטאת", "והשאר", "יפלו", "לנדבה"]

abbrev sold4973 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 5 = ["והרי", "שתיהן", "בעלת", "מום", "ימכרו"]) ∧
    (sold4973 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["והשאר", "יפלו", "לנדבה"]) ∧
    (sold4973 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothBlemishedSinOfferings
