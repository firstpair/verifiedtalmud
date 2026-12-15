import VerifiedTalmud.Catalog
/-! 120a:9–10. Code 1 is fat, 2 congealed fat. Rava: rotev is the fat. Abaye: fat itself imparts food impurity, so it need not combine; rather it is congealed fat. -/
namespace Talmud.BrothAsFatOrCongealedFat
open Catalog

def paragraph9 : List String := ["והרוטב:", "מאי", "רוטב", "אמר", "רבא", "שומנא"]
def paragraph10 : List String := ["א\"ל", "אביי", "הוא", "עצמו", "יטמא", "טומאת", "אוכלין", "אלא", "חלב", "דקריש"]

def words : List String := paragraph9 ++ paragraph10
abbrev meaning (p : Person) : Nat := if p = «rava» then 1 else if p = «abaye» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["מאי", "רוטב", "אמר", "רבא", "שומנא"]) ∧
    (meaning «rava» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["אלא", "חלב", "דקריש"]) ∧
    (meaning «abaye» = 2 ∧ meaning «rava» ≠ meaning «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothAsFatOrCongealedFat
