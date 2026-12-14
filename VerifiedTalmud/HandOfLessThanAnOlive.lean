import VerifiedTalmud.Catalog
/-! 118b:19–20. No; the first flag marks Rabbi Yoḥanan’s view, the second food of less than an olive-bulk. A handle transmits impurity even for less than an olive-bulk. -/
namespace Talmud.HandOfLessThanAnOlive
open Catalog

def paragraph19 : List String := ["אמר", "רב", "אין", "יד", "לפחות", "מכזית", "ואין", "שומר", "לפחות", "מכפול"]
def paragraph20 : List String := ["ורבי", "יוחנן", "אמר", "יש", "יד", "לפחות", "מכזית", "ויש", "שומר", "לפחות", "מכפול"]

def words : List String := paragraph19 ++ paragraph20
abbrev handTransmits (yochananView lessThanOlive : Bool) := yochananView || !lessThanOlive

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["רב", "אין", "יד"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 4 = ["יוחנן", "אמר", "יש", "יד"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["אין", "יד", "לפחות", "מכזית"]) ∧
    (handTransmits false l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["ורבי", "יוחנן", "אמר", "יש", "יד", "לפחות", "מכזית"]) ∧
    (handTransmits true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HandOfLessThanAnOlive
