import VerifiedTalmud.Catalog
/-! 3b:13. Snow is good for the mountains, strong rain for the trees and light rain for the fruit: three, one each. The flags mark that the rain is light and that the crop is at the fruit stage. Rava pairs light rain with fruit; strong rain suits trees instead. -/
namespace Talmud.RavaOnSnowAndRain
open Catalog

def words : List String := ["ואמר", "רבא", "תלגא", "לטורי", "מטרא", "רזיא", "לאילני", "מטרא", "ניחא", "לפירי"]

abbrev benefitedKinds (mountains trees fruit : Nat) : Nat := mountains + trees + fruit
abbrev rainHelpsFruit (light fruitStage : Bool) : Bool := light && fruitStage

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m t f : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["תלגא", "לטורי", "מטרא", "רזיא", "לאילני"]) ∧
    (m = 1 → t = 1 → f = 1 → benefitedKinds m t f = 3) := by
  refine ⟨by decide, ?_⟩
  unfold benefitedKinds
  omega

theorem consequence (l f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["מטרא", "ניחא", "לפירי"]) ∧
    (rainHelpsFruit l f = true ↔ l = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.RavaOnSnowAndRain
