import VerifiedTalmud.Catalog
/-! 82b:24. Measure a whole loaf in four equal groups of units. The time is the time to eat the resulting half, rather than a number of time units. Halve the food quantity used for the house benchmark once more. Choosing units that divide the loaf into quarters avoids rounding. -/
namespace Talmud.TwoMeasuresFromTheSameLoaf
open Catalog

def words : List String := ["חצייה", "לבית", "המנוגע", "וחצי", "חצייה", "לפסול", "את", "הגוייה"]

abbrev house603 (loaf : Nat) := loaf / 2
abbrev food603 (loaf : Nat) := house603 loaf / 2

theorem textualCase (n : Nat) :
    ((words.drop 0).take 3 = ["חצייה", "לבית", "המנוגע"]) ∧
    (house603 (4*n) = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold house603
  omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 5 = ["וחצי", "חצייה", "לפסול", "את", "הגוייה"]) ∧
    (food603 (4*n) = n ∧ house603 (4*n) = 2 * food603 (4*n)) := by
  refine ⟨by decide, ?_⟩
  unfold food603 house603
  omega

end Talmud.TwoMeasuresFromTheSameLoaf
