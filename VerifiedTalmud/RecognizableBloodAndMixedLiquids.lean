import VerifiedTalmud.Catalog
/-! 16b:7–9. Both positions require a mixture. Compare only whether the blood must also remain recognizable. The Rabbis use the explicit naming of both liquids to exclude separate immersions. -/
namespace Talmud.RecognizableBloodAndMixedLiquids
open Catalog

def paragraph7 : List String := ["ורבנן", "ההוא", "לגופיה", "דהכי", "קאמר", "רחמנא", "אטביל", "בדם", "ובמים"]
def paragraph8 : List String := ["ורבי", "ישמעאל", "אם", "כן", "לכתוב", "רחמנא", "וטבל", "בהם", "בדם", "ובמים", "למה", "לי", "לניכר"]
def paragraph9 : List String := ["ורבנן", "אי", "כתב", "רחמנא", "וטבל", "בהם", "הוה", "אמינא", "האי", "לחודיה", "והאי", "לחודיה", "כתב", "רחמנא", "בדם", "ובמים", "לערבן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev meets (yishmael mixed visible : Bool) := mixed && (!yishmael || visible)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (m v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 3 = ["אטביל", "בדם", "ובמים"] ∧
     (words.drop 17).take 5 = ["בדם", "ובמים", "למה", "לי", "לניכר"]) ∧
    (meets true m v ≠ meets false m v ↔ m = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 4 = ["האי", "לחודיה", "והאי", "לחודיה"] ∧
     (words.drop 34).take 5 = ["כתב", "רחמנא", "בדם", "ובמים", "לערבן"]) ∧
    (meets false false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RecognizableBloodAndMixedLiquids
