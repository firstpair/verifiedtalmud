import VerifiedTalmud.Catalog
/-! 16a:2. The first flag marks food, the second a doubt. For food the doubt is ruled impure. ר״ש in this baraita is taken as Rabbi Shimon bar Yoḥai, the Tanna who appears with Rabbi Yose. For vessels the same doubt is ruled pure. -/
namespace Talmud.LiquidsDoubtForFoodAndVessels
open Catalog

def words : List String := ["רבי", "יוסי", "ור\"ש", "אומרים", "לאוכלין", "טמאין", "לכלים", "טהורין"]

abbrev impureByDoubt (forFood doubt : Bool) : Bool := forFood && doubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 2 = ["לאוכלין", "טמאין"]) ∧
    (impureByDoubt true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 2 = ["לכלים", "טהורין"]) ∧
    (impureByDoubt false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LiquidsDoubtForFoodAndVessels
