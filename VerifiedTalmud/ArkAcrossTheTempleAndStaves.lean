import VerifiedTalmud.Catalog
/-! 98a:20–22. Assume the staves run perpendicular to the long axis of the Ark. Compare with the ordinary vessel orientation. Use visible contact and absence of outward penetration as the two constraints in the question. -/
namespace Talmud.ArkAcrossTheTempleAndStaves
open Catalog

def paragraph20 : List String := ["כל", "הכלים", "שבמקדש", "וכו':", "תנו", "רבנן", "כל", "הכלים", "שבמקדש", "ארכן", "לארכו", "של", "בית", "חוץ", "מארון", "שארכו", "לרחבו", "של", "בית", "וכך", "היה", "מונח", "וכך", "היה", "בדיו", "מונחין"]
def paragraph21 : List String := ["מאי", "קאמר", "הכי", "קאמר", "כך", "היה", "מונח", "מדבדיו", "כך", "היה", "מונחין"]
def paragraph22 : List String := ["ובדיו", "מנלן", "דתניא", "(מלכים", "א", "ח,", "ח)", "ויאריכו", "הבדים", "יכול", "לא", "היו", "נוגעין", "בפרוכת", "תלמוד", "לומר", "ויראו", "אי", "ויראו", "יכול", "יהו", "מקרעין", "בפרוכת", "ויוצאין", "תלמוד", "לומר", "(מלכים", "א", "ח,", "ח)", "לא", "יראו", "החוצה", "הא", "כיצד"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev alongLength (ark stavesAlong : Bool) := if ark then !stavesAlong else true
abbrev fitsCurtain (touch protrude : Bool) := touch && !protrude

theorem textualCase (s : Bool) :
    ((words.drop 13).take 6 = ["חוץ", "מארון", "שארכו", "לרחבו", "של", "בית"] ∧
     (words.drop 33).take 4 = ["מדבדיו", "כך", "היה", "מונחין"]) ∧
    (alongLength true s ≠ alongLength false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t p : Bool) :
    ((words.drop 46).take 8 = ["יכול", "לא", "היו", "נוגעין", "בפרוכת", "תלמוד", "לומר", "ויראו"] ∧
     (words.drop 56).take 5 = ["יכול", "יהו", "מקרעין", "בפרוכת", "ויוצאין"] ∧
     (words.drop 67).take 3 = ["לא", "יראו", "החוצה"]) ∧
    (fitsCurtain t p = true ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.ArkAcrossTheTempleAndStaves
