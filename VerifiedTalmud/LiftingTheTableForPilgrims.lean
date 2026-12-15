import VerifiedTalmud.Catalog
/-! 21b:1. Hold construction and all other conditions fixed. Test only the stated exemption for stationary use. Treat lifting on festivals as a regular use even if the table otherwise remains stationary. -/
namespace Talmud.LiftingTheTableForPilgrims
open Catalog

def words : List String := ["כלי", "עץ", "העשוי", "לנחת", "הוא", "וכל", "כלי", "העשוי", "לנחת", "אינו", "מקבל", "טומאה", "וחוצץ", "בפני", "טומאה", "אלא", "מלמד", "שמגביהין", "אותו", "לעולי", "רגלים", "ואומרים", "להם", "ראו", "חיבתכם", "לפני", "המקום", "שסילוקו", "כסדורו", "שנאמר", "(שמואל", "א", "כא,", "ז)", "לשום", "לחם", "חום", "ביום", "הלקחו"]

abbrev fixedExemption (normallyStationary liftedForDisplay : Bool) := normallyStationary && !liftedForDisplay

theorem textualCase (s : Bool) :
    ((words.drop 5).take 10 = ["וכל", "כלי", "העשוי", "לנחת", "אינו", "מקבל", "טומאה", "וחוצץ", "בפני", "טומאה"]) ∧
    (fixedExemption s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 15).take 6 = ["אלא", "מלמד", "שמגביהין", "אותו", "לעולי", "רגלים"]) ∧
    (fixedExemption s true ≠ fixedExemption s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LiftingTheTableForPilgrims
