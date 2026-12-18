import VerifiedTalmud.Catalog
import VerifiedTalmud.MeatInMilkAndBenefit
/-! 115a:11. The question to Reish Lakish continues at 115b:1. Rabbi Yoḥanan cites Rabbi Yehuda HaNasi’s interpretation of the repeated prohibition on eating. Compare the narrow hypothesis in 115b:3 with the full prohibition in the discussion. Rabbi’s own separate source for benefit follows in 115b:4. -/
namespace Talmud.YohananQuestionsTheNeedForAnotherDerivation
open Catalog

def words : List String := ["א\"ל", "רבי", "יוחנן"]

abbrev teaching1442 := Talmud.MeatInMilkAndBenefit.paragraph1
abbrev narrow1442 (benefit : Bool) := !benefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "רבי", "יוחנן"]) ∧
    (teaching1442.drop 3 = ["רבי","לא","תאכלנו","בבשר","בחלב","הכתוב","מדבר"] ∧ narrow1442 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["רבי", "יוחנן"]) ∧
    (narrow1442 b ≠ Talmud.MeatInMilkAndBenefit.forbidden b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YohananQuestionsTheNeedForAnotherDerivation
