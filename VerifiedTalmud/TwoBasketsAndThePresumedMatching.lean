import VerifiedTalmud.Catalog
/-! 36b:7–8. Each measure is presumed to enter the basket of its own kind. Both matches are required to avoid any crossing. Assume the other possible assignment exchanges both measures. Exposure in the ordinary basket then depends on the stated dose and time threshold. -/
namespace Talmud.TwoBasketsAndThePresumedMatching
open Catalog

def paragraph7 : List String := ["איתיביה", "שתי", "קופות", "אחת", "של", "תרומה", "ואחת", "של", "חולין", "ולפניהן", "שתי", "סאין", "אחת", "של", "חולין", "ואחת", "של", "תרומה", "ונפלו", "אלו", "לתוך", "אלו", "שניהן", "מותרין", "שאני", "אומר", "חולין", "לתוך", "חולין", "נפלו", "תרומה", "לתוך", "תרומה", "נפלה"]
def paragraph8 : List String := ["ואי", "ס\"ד", "כזית", "בכדי", "אכילת", "פרס", "אסור", "אמאי", "אמרינן", "שאני", "אומר"]

def words : List String := paragraph7 ++ paragraph8
abbrev mixed130 (ordinaryIntoOrdinary sacredIntoSacred : Bool) := !ordinaryIntoOrdinary || !sacredIntoSacred

theorem textualCase (a b : Bool) :
    ((words.drop 22).take 4 = ["שניהן", "מותרין", "שאני", "אומר"] ∧
     (words.drop 26).take 8 = ["חולין", "לתוך", "חולין", "נפלו", "תרומה", "לתוך", "תרומה", "נפלה"]) ∧
    (mixed130 a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (dose : Bool) :
    ((words.drop 36).take 5 = ["כזית", "בכדי", "אכילת", "פרס", "אסור"] ∧
     (words.drop 41).take 4 = ["אמאי", "אמרינן", "שאני", "אומר"]) ∧
    ((mixed130 false false && dose) = dose ∧ (mixed130 true true && dose) = false) := by
  refine ⟨by decide, ?_⟩
  cases dose <;> decide

end Talmud.TwoBasketsAndThePresumedMatching
