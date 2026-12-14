import VerifiedTalmud.Catalog
/-! 38a:7–9. Stages are 1 for the beginning, 2 for the middle and 3 for the end. Only at the very end. -/
namespace Talmud.ConvulsionAtWhichStage
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חסדא", "פירכוס", "שאמרו", "בסוף", "שחיטה", "מאי", "בסוף", "שחיטה", "באמצע", "שחיטה", "לאפוקי", "תחלת", "שחיטה", "דלא"]
def paragraph8 : List String := ["אמר", "רב", "חסדא", "מנא", "אמינא", "לה", "דתנן", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה", "אימת", "אילימא", "בסוף", "שחיטה", "כל", "היכי", "תיחי", "ותיזיל", "אלא", "לאו", "באמצע", "שחיטה"]
def paragraph9 : List String := ["א\"ל", "רבא", "לעולם", "בסוף", "שחיטה", "שאני", "אומר", "כל", "שאינה", "עושה", "כן", "בסוף", "שחיטה", "בידוע", "שנשמתה", "נטולה", "הימנה", "קודם", "לכן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev counts (stage : Nat) (followsRava : Bool) : Bool := if followsRava then stage == 3 else decide (stage ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חסדא", "פירכוס"]) else
  if p = «rava» then decide ((words.drop 43).take 3 = ["רבא", "לעולם", "בסוף"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["לאפוקי", "תחלת", "שחיטה", "דלא"]) ∧
    (counts 1 false = false ∧ counts 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 3 = ["לעולם", "בסוף", "שחיטה"]) ∧
    (counts 2 true = false ∧ counts 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvulsionAtWhichStage
