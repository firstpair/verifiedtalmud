import VerifiedTalmud.Catalog
/-! 14b:3. The first flag marks Rav’s view, the second the improvement (as against the purchase money). Rav: he recovers both the money and the improvement; Shmuel: only the money. Rav two (money and improvement), Shmuel one (money). Shmuel is shmuel-(amora). -/
namespace Talmud.FieldThatWasNotTheSellers
open Catalog

def words : List String := ["איתמר", "המוכר", "שדה", "לחבירו", "ונמצאת", "שאינה", "שלו", "רב", "אמר", "יש", "לו", "מעות", "ויש", "לו", "שבח", "ושמואל", "אמר", "מעות", "יש", "לו", "שבח", "אין", "לו"]

abbrev recovers (ravView improvementPart : Bool) : Bool := ravView || !improvementPart
abbrev partsRecovered (p : Person) : Nat := if p = «rav» then 2 else if p = «shmuel-(amora)» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 8 = ["רב", "אמר", "יש", "לו", "מעות", "ויש", "לו", "שבח"]) ∧
    (recovers r i = true ↔ (r = true ∨ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 8 = ["ושמואל", "אמר", "מעות", "יש", "לו", "שבח", "אין", "לו"]) ∧
    (partsRecovered «rav» = 2 ∧ partsRecovered «shmuel-(amora)» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldThatWasNotTheSellers
