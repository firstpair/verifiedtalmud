import VerifiedTalmud.Catalog
/-! 30a:12. Record reliance on the sleeper in the reported reply as a textual position only. Track the rejected premise separately from the conclusion about it. -/
namespace Talmud.HilqiahsDaytimeDistinctionAndItsRejection
open Catalog

def words : List String := ["שמעיה", "דרב", "חלקיה", "בר", "טובי", "איגליא", "ההוא", "קיסתא", "דמיא", "והוה", "ניים", "גבה", "אתא", "לגביה", "דרב", "חלקיה", "בר", "טובי", "א\"ל", "הרי", "אמרו", "אימת", "ישן", "עליהן", "והני", "מילי", "ביממא", "אבל", "בליליא", "לא", "ולא", "היא", "לא", "שנא", "ביממא", "ול\"ש", "בליליא", "אימת", "ישן", "עליהן", "לא", "אמרינן"]

abbrev attributed (day : Bool) := day
abbrev conclusion (_day : Bool) := false
abbrev consulted := «hilqiah-b-tobi»

def inPassage (p : Person) : Bool :=
  if p = «hilqiah-b-tobi» then decide ((words.drop 1).take 4 = ["דרב", "חלקיה", "בר", "טובי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 12).take 6 = ["אתא", "לגביה", "דרב", "חלקיה", "בר", "טובי"] ∧
     (words.drop 24).take 6 = ["והני", "מילי", "ביממא", "אבל", "בליליא", "לא"]) ∧
    (consulted = «hilqiah-b-tobi» ∧ (attributed d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «hilqiah-b-tobi» = true ∧
     (words.drop 30).take 12 = ["ולא", "היא", "לא", "שנא", "ביממא", "ול\"ש", "בליליא", "אימת", "ישן", "עליהן", "לא", "אמרינן"]) ∧
    (attributed d ≠ conclusion d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HilqiahsDaytimeDistinctionAndItsRejection
