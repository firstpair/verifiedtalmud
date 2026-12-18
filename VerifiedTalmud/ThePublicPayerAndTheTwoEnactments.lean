import VerifiedTalmud.Catalog
import VerifiedTalmud.SevenOrdinancesOfTheCourt
import VerifiedTalmud.TwoEnactmentsForTheHighPriestsOffering
/-! 51b:16. The objection that follows cites the court’s provision when the High Priest has died and no successor has yet been appointed. Compare both facts in the cited rule. Use Rabbi Abbahu’s answer at 51b:20–21. During the vacancy the first enactment shifts the cost to heirs and the second restores public funding. -/
namespace Talmud.ThePublicPayerAndTheTwoEnactments
open Catalog

def words : List String := ["וסבר", "ר\"ש", "משל", "ציבור", "דאורייתא"]

abbrev vacancy1426 := Talmud.SevenOrdinancesOfTheCourt.fromPublic
abbrev payer1426 := Talmud.TwoEnactmentsForTheHighPriestsOffering.payer

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["וסבר", "ר\"ש", "משל", "ציבור", "דאורייתא"]) ∧
    (vacancy1426 d s = true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 3 = ["משל", "ציבור", "דאורייתא"]) ∧
    (payer1426 0 = "public" ∧ payer1426 1 = "heirs" ∧ payer1426 2 = payer1426 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePublicPayerAndTheTwoEnactments
