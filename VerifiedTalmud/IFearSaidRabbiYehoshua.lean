import VerifiedTalmud.Catalog
/-! 15b:8. The flag says whether Beit Shammai acted on their view. There would be nothing to fear. -/
namespace Talmud.IFearSaidRabbiYehoshua
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "עשו", "היינו", "דקאמר", "מתיירא", "אני", "אלא", "אי", "אמרת", "לא", "עשו", "אמאי", "קאמר", "מתיירא", "אני", "ונהי", "נמי", "דעשו", "מאי", "מתיירא", "אני"]

abbrev fear2837 (acted : Bool) : Bool := acted

theorem textualCase  :
    ((words.drop 0).take 8 = ["אי", "אמרת", "בשלמא", "עשו", "היינו", "דקאמר", "מתיירא", "אני"]) ∧
    (fear2837 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["אלא", "אי", "אמרת", "לא", "עשו", "אמאי", "קאמר", "מתיירא", "אני"]) ∧
    (fear2837 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IFearSaidRabbiYehoshua
