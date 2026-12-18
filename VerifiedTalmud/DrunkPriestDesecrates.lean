import VerifiedTalmud.Catalog
/-! 17b:7. The flag says whether he drank wine. To distinguish the holy and the profane. -/
namespace Talmud.DrunkPriestDesecrates
open Catalog

def words : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "דתניא", "מנין", "לשתויי", "יין", "שאם", "עבד", "חילל", "תלמוד", "לומר", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "וגו'", "(ויקרא", "י,", "י)", "ולהבדיל", "בין", "הקודש", "ובין", "החול", "מחוסר", "בגדים", "ושלא", "רחוץ", "ידים", "ורגלים", "מנין"]

abbrev desecrates2881 (drankWine : Bool) : Bool := drankWine

theorem textualCase  :
    ((words.drop 6).take 6 = ["מנין", "לשתויי", "יין", "שאם", "עבד", "חילל"]) ∧
    (desecrates2881 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["ולהבדיל", "בין", "הקודש", "ובין", "החול"]) ∧
    (desecrates2881 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrunkPriestDesecrates
