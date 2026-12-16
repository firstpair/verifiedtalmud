import VerifiedTalmud.Catalog
/-! 154a:7. Each coordinate records acceptance of the attempt to invalidate the deed. Holding the giver’s claim rejected leaves two possible answers about the witnesses. Paragraph six allows the Sages to accept the witnesses because of their special evidentiary standing. Fixing that answer alone leaves the giver’s case undetermined. -/
namespace Talmud.WhyBothDeedDisputesAreNeeded
open Catalog

def words : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "ר'", "מאיר", "אבל", "בהך", "אימא", "מודה", "להו", "לרבנן", "צריכא"]

abbrev admits492 (giver witnesses : Bool) := (giver,witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["מאיר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 10 = ["בהא", "קאמר", "ר'", "מאיר", "אבל", "בהך", "אימא", "מודה", "להו", "לרבנן"]) ∧
    ((admits492 false w).1 = false ∧ admits492 false w ≠ admits492 false (!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 1 = ["צריכא"]) ∧
    ((admits492 g true).2 = true ∧ admits492 g true ≠ admits492 (!g) true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WhyBothDeedDisputesAreNeeded
