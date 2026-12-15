import VerifiedTalmud.Catalog
/-! 26a:6. Rav Idi bar Avin reserves the choice of method. Leave his numbered namesakes unresolved. Assume payment has occurred. Compare the two methods after payment, using written for a completed transfer by deed. -/
namespace Talmud.ChoosingHowTheLandIsAcquired
open Catalog

def words : List String := ["כי", "הא", "דרב", "אידי", "בר", "אבין", "כי", "זבין", "ארעא", "אמר", "אי", "בעינא", "בכספא", "איקני", "אי", "בעינא", "בשטרא", "איקני", "אי", "בעינא", "בכספא", "איקני", "דאי", "בעיתו", "למיהדר", "לא", "מציתו", "הדריתו", "ואי", "בעינא", "בשטרא", "איקני", "דאי", "בעינא", "למיהדר", "הדרנא", "בי:"]

abbrev finalSale (chooseMoney paid written : Bool) := if chooseMoney then paid else written

theorem textualCase (w : Bool) :
    ((words.drop 2).take 4 = ["דרב", "אידי", "בר", "אבין"] ∧
     (words.drop 18).take 10 = ["אי", "בעינא", "בכספא", "איקני", "דאי", "בעיתו", "למיהדר", "לא", "מציתו", "הדריתו"]) ∧
    (finalSale true true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 28).take 9 = ["ואי", "בעינא", "בשטרא", "איקני", "דאי", "בעינא", "למיהדר", "הדרנא", "בי:"]) ∧
    (finalSale true true w ≠ finalSale false true w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ChoosingHowTheLandIsAcquired
