import VerifiedTalmud.Catalog
/-! 5b:1–2. Asked. Also. -/
namespace Talmud.InspectionToInspection
open Catalog

def paragraph1 : List String := ["מפקידה", "לפקידה", "מיבעיא"]
def paragraph2 : List String := ["מהו", "דתימא", "מעת", "לעת", "חשו", "בה", "רבנן", "לפסידא", "דטהרות", "אבל", "מפקידה", "לפקידה", "לא", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev retroactive5475 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מפקידה", "לפקידה", "מיבעיא"]) ∧
    (retroactive5475 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אבל", "מפקידה", "לפקידה", "לא", "קמ\"ל"]) ∧
    (retroactive5475 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InspectionToInspection
