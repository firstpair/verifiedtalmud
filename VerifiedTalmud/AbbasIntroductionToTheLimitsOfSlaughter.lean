import VerifiedTalmud.Catalog
import VerifiedTalmud.UnfitSlaughterLimits
/-! 85a:21. Append the already checked opening of Chullin 85b:1. The limitation on Meir’s statement follows Rabbi Abba’s reporting formula. Use the 85b model where 1 denotes permission to eat and 2 removal of carcass impurity. Other indices represent the disputed general case. -/
namespace Talmud.AbbasIntroductionToTheLimitsOfSlaughter
open Catalog

def words : List String := ["אמר", "רבי", "אבא"]

abbrev speaker := «rabbi-abba»
abbrev rule := Talmud.UnfitSlaughterLimits.effective
abbrev joined := words ++ Talmud.UnfitSlaughterLimits.paragraph1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "אבא"]) ∧
    (speaker = «rabbi-abba» ∧ joined.take 8 = ["אמר","רבי","אבא","לא","לכל","אמר","ר'","מאיר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "אבא"]) ∧
    (rule true n = rule false n ↔ n = 1 ∨ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold rule Talmud.UnfitSlaughterLimits.effective; split <;> simp_all

end Talmud.AbbasIntroductionToTheLimitsOfSlaughter
