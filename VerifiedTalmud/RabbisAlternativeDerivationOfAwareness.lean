import VerifiedTalmud.Catalog
/-! 4a:14. The introductory phrase says the proof is unnecessary and introduces a citation. The positive derivation follows on Shevuot 4b. Assume the reading of concealment and subsequent knowledge in 4b:1. Test the awareness conditions alone. -/
namespace Talmud.RabbisAlternativeDerivationOfAwareness
open Catalog

def words : List String := ["רבי", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר"]

abbrev speaker := «rabi»
abbrev awareness (prior later : Bool) := prior && later

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["רבי", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר"]) ∧
    (speaker = «rabi» ∧ (words.drop 2).take 2 = ["אינו","צריך"] ∧ words.drop 4 = ["הרי","הוא","אומר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 3 = ["הרי", "הוא", "אומר"]) ∧
    (awareness p l ≠ l ↔ p = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.RabbisAlternativeDerivationOfAwareness
