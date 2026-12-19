import VerifiedTalmud.Catalog
/-! 107b:1. Near mincha. Satiated. -/
namespace Talmud.NearMinchaEatingMatza
open Catalog

def words : List String := ["ואתי", "לאימנועי", "מלמיעבד", "פסחא", "או", "דילמא", "סמוך", "למנחה", "קטנה", "תנן", "ומשום", "מצה", "דילמא", "אתי", "למיכלה", "למצה", "אכילה", "גסה"]

abbrev appetite5690 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["סמוך", "למנחה", "קטנה", "תנן"]) ∧
    (appetite5690 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["דילמא", "אתי", "למיכלה", "למצה", "אכילה", "גסה"]) ∧
    (appetite5690 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NearMinchaEatingMatza
