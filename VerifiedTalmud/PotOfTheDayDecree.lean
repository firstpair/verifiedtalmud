import VerifiedTalmud.Catalog
/-! 76a:1–2. Not spoiled taste. Decree. -/
namespace Talmud.PotOfTheDayDecree
open Catalog

def paragraph1 : List String := ["בת", "יומא", "דלאו", "נותן", "טעם", "לפגם", "הוא"]
def paragraph2 : List String := ["מכאן", "ואילך", "לישתרי", "גזירה", "קדירה", "שאינה", "בת", "יומא", "משום", "קדירה", "בת", "יומא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden4687 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["בת", "יומא", "דלאו", "נותן", "טעם", "לפגם", "הוא"]) ∧
    (forbidden4687 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["גזירה", "קדירה", "שאינה", "בת", "יומא", "משום", "קדירה", "בת", "יומא"]) ∧
    (forbidden4687 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PotOfTheDayDecree
