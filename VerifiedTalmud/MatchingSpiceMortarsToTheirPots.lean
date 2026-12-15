import VerifiedTalmud.Catalog
/-! 36b:4–6. Assume a bijection of two mortars to two pots. The destinations are either both matched or both crossed. Model this answer’s use of rabbinic status for spice teruma, leaving the Torah quantity dispute open. -/
namespace Talmud.MatchingSpiceMortarsToTheirPots
open Catalog

def paragraph4 : List String := ["איתיביה", "שתי", "מדוכות", "אחת", "של", "תרומה", "ואחת", "של", "חולין", "ולפניו", "שתי", "קדירות", "אחת", "של", "תרומה", "ואחת", "של", "חולין", "ונפלו", "אלו", "לתוך", "אלו", "שתיהן", "מותרות", "שאני", "אומר", "חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"]
def paragraph5 : List String := ["ואי", "סלקא", "דעתך", "כזית", "בכדי", "אכילת", "פרס", "דאורייתא", "אמאי", "אמרינן", "שאני", "אומר"]
def paragraph6 : List String := ["אלא", "מאי", "היתר", "מצטרף", "לאיסור", "אמאי", "אמרי'", "שאני", "אומר", "אלא", "הנח", "לתרומת", "תבלין", "דרבנן", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev matched (ordinaryIntoOrdinary sacredIntoSacred : Bool) := ordinaryIntoOrdinary && sacredIntoSacred
abbrev invoke (rabbinic possible : Bool) := rabbinic && possible

theorem textualCase (a : Bool) :
    ((words.drop 1).take 8 = ["שתי", "מדוכות", "אחת", "של", "תרומה", "ואחת", "של", "חולין"] ∧
     (words.drop 26).take 8 = ["חולין", "לתוך", "חולין", "נפלו", "ותרומה", "לתוך", "תרומה", "נפלה"]) ∧
    (matched a a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 42).take 4 = ["אמאי", "אמרינן", "שאני", "אומר"] ∧
     (words.drop 55).take 6 = ["אלא", "הנח", "לתרומת", "תבלין", "דרבנן", "היא"]) ∧
    (invoke true p = p ∧ invoke false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MatchingSpiceMortarsToTheirPots
