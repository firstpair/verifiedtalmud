import VerifiedTalmud.Catalog
/-! 23a:12. Take a general dispute to predict disagreement everywhere. The hypothetical restriction to cases without formation language also predicts disagreement for the snake. Both domestic and wild animals have the language of formation in this argument. The restricted prediction is hypothetical. -/
namespace Talmud.WhatTheSnakeExampleWouldLeaveOpen
open Catalog

def words : List String := ["אי", "תנא", "נחש", "הוה", "אמינא", "בנחש", "הוא", "דפליגי", "רבנן", "עליה", "דר\"מ", "דלא", "כתיב", "ביה", "יצירה", "אבל", "בהמה", "וחיה", "לא", "פליגי", "דכתיבא", "ביה", "יצירה"]

abbrev conjecturedDispute (formationWritten : Bool) := !formationWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["דר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 11 = ["אי", "תנא", "נחש", "הוה", "אמינא", "בנחש", "הוא", "דפליגי", "רבנן", "עליה", "דר\"מ"]) ∧
    (conjecturedDispute false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 8 = ["אבל", "בהמה", "וחיה", "לא", "פליגי", "דכתיבא", "ביה", "יצירה"]) ∧
    (conjecturedDispute f ≠ true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhatTheSnakeExampleWouldLeaveOpen
