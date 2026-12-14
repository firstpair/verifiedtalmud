import VerifiedTalmud.Catalog
/-! 37a:4–5. Split wheat, crushed wheat, semolina, groats, barley groats and rice: six. He says it is, with karet for its leaven; whether rice counts as grain follows his view (second flag), not the Rabbis’. -/
namespace Talmud.RiceAsAGrainAndAsACookedDish
open Catalog

def paragraph4 : List String := ["ואורז", "לאו", "מעשה", "קדרה", "הוא", "והתניא", "אלו", "הן", "מעשה", "קדרה", "חילקא", "טרגיס", "סולת", "זריז", "וערסן", "ואורז"]
def paragraph5 : List String := ["הא", "מני", "רבי", "יוחנן", "בן", "נורי", "היא", "דתניא", "רבי", "יוחנן", "בן", "נורי", "אומר", "אורז", "מין", "דגן", "הוא", "וחייבין", "על", "חמוצו", "כרת", "ואדם", "יוצא", "בו", "ידי", "חובתו", "בפסח", "אבל", "רבנן", "לא"]

def words : List String := paragraph4 ++ paragraph5
def cookedDishes : List String := ["חילקא", "טרגיס", "סולת", "זריז", "ערסן", "אורז"]
abbrev isGrain (rice yohananView : Bool) := !rice || yohananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 24).take 5 = ["רבי", "יוחנן", "בן", "נורי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 10).take 6 = ["חילקא", "טרגיס", "סולת", "זריז", "וערסן", "ואורז"]) ∧
    (cookedDishes.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 29).take 4 = ["אורז", "מין", "דגן", "הוא"]) ∧
    (isGrain true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.RiceAsAGrainAndAsACookedDish
