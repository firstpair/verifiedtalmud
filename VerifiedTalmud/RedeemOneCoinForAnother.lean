import VerifiedTalmud.Catalog
/-! 45b:3. Permitted. Difficult. -/
namespace Talmud.RedeemOneCoinForAnother
open Catalog

def words : List String := ["בשלמא", "להך", "לישנא", "דאמרת", "דמדאורייתא", "משרא", "שרי", "ורבנן", "הוא", "דגזרו", "ביה", "היינו", "דקתני", "יעשה", "ולא", "יעשה", "אלא", "להך", "לישנא", "דאמרת", "דמדאורייתא", "פליגי", "מחללינן", "ולא", "מחללינן", "מבעי", "ליה", "קשיא"]

abbrev difficult5347 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["דמדאורייתא", "משרא", "שרי", "ורבנן", "הוא", "דגזרו", "ביה"]) ∧
    (difficult5347 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["מחללינן", "ולא", "מחללינן", "מבעי", "ליה", "קשיא"]) ∧
    (difficult5347 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemOneCoinForAnother
