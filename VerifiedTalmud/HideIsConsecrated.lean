import VerifiedTalmud.Catalog
/-! 103a:9. The flag says whether it is the hide. Consecrated. -/
namespace Talmud.HideIsConsecrated
open Catalog

def words : List String := ["לא", "מיבעיא", "למ\"ד", "קדשי", "בדק", "הבית", "תפסי", "מדאורייתא", "אלא", "אפילו", "למ\"ד", "לא", "תפסי", "הני", "מילי", "בשר", "אבל", "עור", "תפיס"]

abbrev takesEffect3678 (hide : Bool) : Bool := hide

theorem textualCase  :
    ((words.drop 8).take 8 = ["אלא", "אפילו", "למ\"ד", "לא", "תפסי", "הני", "מילי", "בשר"]) ∧
    (takesEffect3678 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["אבל", "עור", "תפיס"]) ∧
    (takesEffect3678 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HideIsConsecrated
