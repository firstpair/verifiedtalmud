import VerifiedTalmud.Catalog
/-! 16a:8. The proposed attribution to Rabbi Yehuda distinguishes judgment on Rosh HaShana from sealing on Yom Kippur for people. Dates count days of Tishrei. The human entry on Rosh HaShana rules out the proposed uniform reading as sealing. This test only addresses that entry. -/
namespace Talmud.JudgmentOrSentenceForHumanity
open Catalog

def words : List String := ["וכי", "תימא", "לעולם", "ר'", "יהודה", "היא", "וכי", "קתני", "מתניתין", "אגזר", "דין", "אי", "הכי", "קשיא", "אדם"]

abbrev human802 (sealing : Bool) := if sealing then (10 : Nat) else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 11 = ["וכי", "תימא", "לעולם", "ר'", "יהודה", "היא", "וכי", "קתני", "מתניתין", "אגזר", "דין"]) ∧
    (human802 true = 10 ∧ human802 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["אי", "הכי", "קשיא", "אדם"]) ∧
    (human802 s = 1 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JudgmentOrSentenceForHumanity
