import VerifiedTalmud.Catalog
/-! 46b:2. Not needed. Needed. -/
namespace Talmud.BaldNaziriteRazor
open Catalog

def words : List String := ["ואלא", "הא", "דתניא", "זאת", "תורת", "הנזיר", "בין", "שיש", "לו", "שער", "בין", "שאין", "לו", "שער", "הכי", "נמי", "דלא", "מעכבא", "והתניא", "נזיר", "ממורט", "בש\"א", "אינו", "צריך", "להעביר", "תער", "על", "ראשו", "וב\"ה", "אומרים", "צריך", "להעביר", "תער", "על", "ראשו"]

abbrev razor4948 : Bool := true

theorem textualCase  :
    ((words.drop 21).take 5 = ["בש\"א", "אינו", "צריך", "להעביר", "תער"]) ∧
    (razor4948 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["וב\"ה", "אומרים", "צריך", "להעביר", "תער", "על", "ראשו"]) ∧
    (razor4948 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaldNaziriteRazor
