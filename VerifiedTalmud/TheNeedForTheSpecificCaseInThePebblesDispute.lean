import VerifiedTalmud.Catalog
/-! 18b:16. Use the proposed parallel between Yehuda and Sumkhos and between Elazar and the Sages. Express full and half damages in half units. Model the rejected classification as full liability on both sides. Positive loss distinguishes the two views only under the propelled-material reading. -/
namespace Talmud.TheNeedForTheSpecificCaseInThePebblesDispute
open Catalog

def words : List String := ["ולימא", "רב", "יהודה", "הלכה", "כסומכוס", "ולימא", "רבי", "אלעזר", "הלכה", "כרבנן", "גללים", "אצטריכא", "ליה", "ס\"ד", "אמינא", "הואיל", "ובתר", "גופיה", "גרירין", "כגופיה", "דמי", "קמ\"ל"]

abbrev twicePayment (sumkhos direct : Bool) (loss : Nat) := if sumkhos || direct then 2*loss else loss

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «sumkhos» then decide ((words.drop 4).take 1 = ["כסומכוס"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 10 = ["ולימא", "רב", "יהודה", "הלכה", "כסומכוס", "ולימא", "רבי", "אלעזר", "הלכה", "כרבנן"]) ∧
    (twicePayment true false n = twicePayment false false n + n) := by
  refine ⟨by decide, ?_⟩
  simp [twicePayment] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 7 = ["הואיל", "ובתר", "גופיה", "גרירין", "כגופיה", "דמי", "קמ\"ל"]) ∧
    (0 < n → twicePayment true true n = twicePayment false true n ∧ twicePayment true false n ≠ twicePayment false false n) := by
  refine ⟨by decide, ?_⟩
  simp [twicePayment] <;> omega

end Talmud.TheNeedForTheSpecificCaseInThePebblesDispute
