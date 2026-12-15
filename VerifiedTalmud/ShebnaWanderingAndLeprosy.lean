import VerifiedTalmud.Catalog
/-! 26a:25–26. Rav reads “wandering of a man”: it is harder than a woman’s; base is a unit scale. Rabbi Yosei son of Rabbi Ḥanina: Shebna was struck with leprosy, by the word “wrap” here and of the leper; flags: same word, he was wrapped. -/
namespace Talmud.ShebnaWanderingAndLeprosy
open Catalog

def paragraph25 : List String := ["אמר", "רב", "טלטולא", "דגברא", "קשי", "מדאיתתא"]
def paragraph26 : List String := ["(ישעיהו", "כב,", "יז)", "ועטך", "עטה", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "מלמד", "שפרחה", "בו", "צרעת", "כתיב", "הכא", "ועטך", "עטה", "וכתיב", "התם", "(ויקרא", "יג,", "מה)", "ועל", "שפם", "יעטה"]

def words : List String := paragraph25 ++ paragraph26
abbrev harshness (man : Bool) (base : Nat) : Nat := if man then base + 1 else base
abbrev leprous (sameWord wrapped : Bool) : Bool := sameWord && wrapped

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 12).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 2).take 4 = ["טלטולא", "דגברא", "קשי", "מדאיתתא"]) ∧
    (harshness true 1 > harshness false 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 4 = ["מלמד", "שפרחה", "בו", "צרעת"]) ∧
    (leprous true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShebnaWanderingAndLeprosy
