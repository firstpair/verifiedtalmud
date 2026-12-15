import VerifiedTalmud.Catalog
/-! 10b:4–5. The flag marks a day counting for both purposes, the number is the days needed to take root. Read as Rabbi Meir’s, thirty days are for the planting to take root, so otherwise thirty-one would be needed. Rabbi Meir holds that the thirtieth day counts for both the rooting and the year, so thirty days are enough. -/
namespace Talmud.ThirtyDaysToTakeRoot
open Catalog

def paragraph4 : List String := ["אלא", "לעולם", "ר\"מ", "וכי", "קאמר", "ל'", "לקליטה"]
def paragraph5 : List String := ["אי", "הכי", "ל\"א", "בעי", "קא", "סבר", "יום", "ל'", "עולה", "לכאן", "ולכאן"]

def words : List String := paragraph4 ++ paragraph5
abbrev daysNeeded (dayCountsBoth : Bool) (rooting : Nat) : Nat := if dayCountsBoth then rooting else rooting + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 4 = ["וכי", "קאמר", "ל'", "לקליטה"]) ∧
    (daysNeeded false 30 = 31) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["קא", "סבר", "יום", "ל'", "עולה", "לכאן", "ולכאן"]) ∧
    (daysNeeded true 30 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyDaysToTakeRoot
