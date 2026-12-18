import VerifiedTalmud.Catalog
/-! 30b:10. The flag says whether it is a cat. The baraita speaks of a cat. -/
namespace Talmud.ExposedWaterForACat
open Catalog

def words : List String := ["אמר", "מר", "לא", "ישקה", "מהן", "לא", "בהמתו", "ולא", "בהמת", "חבירו", "והתניא", "אבל", "משקהו", "לבהמת", "עצמו", "כי", "תניא", "ההיא", "לשונרא", "אי", "הכי", "דחבריה", "נמי", "דחבריה", "כחיש", "דידיה", "נמי", "כחיש", "הדר", "בריא", "דחבריה", "נמי", "הדר", "בריא", "זימנין", "דבעי", "לזבונא", "ומפסיד", "ליה", "מיניה"]

abbrev mayGive2943 (cat : Bool) : Bool := cat

theorem textualCase  :
    ((words.drop 2).take 8 = ["לא", "ישקה", "מהן", "לא", "בהמתו", "ולא", "בהמת", "חבירו"]) ∧
    (mayGive2943 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["כי", "תניא", "ההיא", "לשונרא"]) ∧
    (mayGive2943 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExposedWaterForACat
