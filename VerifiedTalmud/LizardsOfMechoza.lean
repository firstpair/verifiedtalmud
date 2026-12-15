import VerifiedTalmud.Catalog
/-! 56a:10. While their skeleton is intact. The first flag is an intact skeleton; the second that it is a creeping animal. Reish Lakish: a burned creeping animal whose skeleton remains is impure, matching Rava. -/
namespace Talmud.LizardsOfMechoza
open Catalog

def words : List String := ["אמר", "רבא", "הני", "זבוגי", "דמחוזא", "כי", "שלדן", "קיימת", "טמאין", "ואמר", "ריש", "לקיש", "שרץ", "שנשרף", "ושלדו", "קיימת", "טמא"]

abbrev impureCarcass (skeletonIntact creepingAnimal : Bool) : Bool := skeletonIntact && creepingAnimal
abbrev sayers : List Person := [«rava», «rabbi-shimon-b-lakish»]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 4 = ["כי", "שלדן", "קיימת", "טמאין"]) ∧
    (impureCarcass true true = true ∧ impureCarcass false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["שרץ", "שנשרף", "ושלדו", "קיימת", "טמא"]) ∧
    (sayers = [«rava», «rabbi-shimon-b-lakish»] ∧ impureCarcass true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LizardsOfMechoza
