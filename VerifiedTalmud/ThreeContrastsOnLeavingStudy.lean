import VerifiedTalmud.Catalog
/-! 28b:5. The prayer contrasts study with idle speech despite a shared early start. For the two paths described, receipt of reward accompanies running toward life in the world to come. -/
namespace Talmud.ThreeContrastsOnLeavingStudy
open Catalog

def words : List String := ["ביציאתו", "מהו", "אומר", "מודה", "אני", "לפניך", "ה'", "אלהי", "ששמת", "חלקי", "מיושבי", "בית", "המדרש", "ולא", "שמת", "חלקי", "מיושבי", "קרנות", "שאני", "משכים", "והם", "משכימים", "אני", "משכים", "לדברי", "תורה", "והם", "משכימים", "לדברים", "בטלים", "אני", "עמל", "והם", "עמלים", "אני", "עמל", "ומקבל", "שכר", "והם", "עמלים", "ואינם", "מקבלים", "שכר", "אני", "רץ", "והם", "רצים", "אני", "רץ", "לחיי", "העולם", "הבא", "והם", "רצים", "לבאר", "שחת:"]

abbrev course547 (study : Bool) := if study then ("Torah", true, "life") else ("idle words", false, "pit")

theorem textualCase  :
    ((words.drop 22).take 8 = ["אני", "משכים", "לדברי", "תורה", "והם", "משכימים", "לדברים", "בטלים"]) ∧
    ((course547 true).1 = "Torah" ∧ (course547 false).1 = "idle words") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 34).take 9 = ["אני", "עמל", "ומקבל", "שכר", "והם", "עמלים", "ואינם", "מקבלים", "שכר"] ∧
     (words.drop 47).take 9 = ["אני", "רץ", "לחיי", "העולם", "הבא", "והם", "רצים", "לבאר", "שחת:"]) ∧
    ((course547 s).2.1 = true ↔ (course547 s).2.2 = "life") := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeContrastsOnLeavingStudy
