import VerifiedTalmud.Catalog
/-! 64b:1. The flag says whether it is an unopened chick. Rabbinic; the verse is support. -/
namespace Talmud.UnopenedChicksRabbinic
open Catalog

def words : List String := ["לרבות", "אפרוחים", "שלא", "נפתחו", "עיניהם", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

abbrev lashes3414 (embryo : Bool) : Bool := !embryo

theorem textualCase  :
    ((words.drop 0).take 5 = ["לרבות", "אפרוחים", "שלא", "נפתחו", "עיניהם"]) ∧
    (lashes3414 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (lashes3414 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnopenedChicksRabbinic
