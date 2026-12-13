import VerifiedTalmud.Catalog
/-! 10b:12–13. Outside means completely outside. A return home illustrates why exit alone does not select the prescribed location. The distinction between under and beside the lintel supplies the second counterexample. -/
namespace Talmud.AhaDoorwayConditions
open Catalog

def paragraph12 : List String := ["תניא", "דלא", "כרב", "אחא", "בר", "יעקב", "ויצא", "הכהן", "מן", "הבית", "יכול", "ילך", "לתוך", "ביתו", "ויסגיר", "תלמוד", "לומר", "אל", "פתח", "הבית"]
def paragraph13 : List String := ["אי", "פתח", "הבית", "יכול", "יעמוד", "תחת", "המשקוף", "ויסגיר", "תלמוד", "לומר", "מן", "הבית", "עד", "שיצא", "מן", "הבית", "כולו", "הא", "כיצד", "עומד", "בצד", "המשקוף", "ומסגיר"]

def words : List String := paragraph12 ++ paragraph13
abbrev place (near outside : Bool) := near = true ∧ outside = true

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 3).take 1 = ["אחא"]) else
  false

theorem textualCase (near outside : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["יכול", "ילך", "לתוך", "ביתו"] ∧
     (words.drop 17).take 3 = ["אל", "פתח", "הבית"] ∧
     (words.drop 32).take 5 = ["עד", "שיצא", "מן", "הבית", "כולו"]) ∧
    ((outside = true ∧ ¬ place near outside) ↔ outside = true ∧ near = false) := by
  refine ⟨by decide, ?_⟩
  cases near <;> cases outside <;> decide

theorem consequence (near outside : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 23).take 4 = ["יכול", "יעמוד", "תחת", "המשקוף"] ∧
     (words.drop 39).take 4 = ["עומד", "בצד", "המשקוף", "ומסגיר"]) ∧
    ((near = true ∧ ¬ place near outside) ↔ near = true ∧ outside = false) := by
  refine ⟨by decide, ?_⟩
  cases near <;> cases outside <;> decide

end Talmud.AhaDoorwayConditions
