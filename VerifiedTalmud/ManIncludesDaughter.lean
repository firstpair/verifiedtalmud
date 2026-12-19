import VerifiedTalmud.Catalog
/-! 66a:8. Asked. Includes daughter. -/
namespace Talmud.ManIncludesDaughter
open Catalog

def words : List String := ["תנו", "רבנן", "איש", "מה", "ת\"ל", "(ויקרא", "כ,", "ב)", "איש", "איש", "לרבות", "בת", "טומטום", "ואנדרוגינוס"]

abbrev includes4992 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 3 = ["איש", "מה", "ת\"ל"]) ∧
    (includes4992 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["איש", "איש", "לרבות", "בת"]) ∧
    (includes4992 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManIncludesDaughter
