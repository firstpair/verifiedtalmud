import VerifiedTalmud.Catalog
/-! 93b:5. The aligned exchange supplies the speakers. Under Abaye’s challenge, leaving at an unusual hour introduces initial negligence even when rescue later became impossible. Hold the initially negligent departure fixed. This is the force of the challenge before its resolution. -/
namespace Talmud.TheShepherdsUnusualHour
open Catalog

def words : List String := ["מאי", "לאו", "דעל", "בעידנא", "דעיילי", "אינשי", "לא", "דעל", "בעידנא", "דלא", "עיילי", "אינשי", "אי", "הכי", "אמאי", "פטור", "תחילתו", "בפשיעה", "וסופו", "באונס", "חייב"]

abbrev objection548 (usual couldRescue : Bool) := !usual || couldRescue

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["מאי", "לאו"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 2 = ["לא", "דעל"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 6 = ["מאי", "לאו", "דעל", "בעידנא", "דעיילי", "אינשי"] ∧
     (words.drop 6).take 6 = ["לא", "דעל", "בעידנא", "דלא", "עיילי", "אינשי"]) ∧
    (objection548 false false = true ∧ objection548 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 9 = ["אי", "הכי", "אמאי", "פטור", "תחילתו", "בפשיעה", "וסופו", "באונס", "חייב"]) ∧
    (objection548 false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheShepherdsUnusualHour
