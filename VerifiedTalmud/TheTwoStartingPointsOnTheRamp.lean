import VerifiedTalmud.Catalog
/-! 22b:1. Rav Pappa begins the question on 22a. Measure from the junction down the ramp using half-open intervals. Excluding the base and ledge shifts the origin by one cubit each. The first and last two cubits of the combined span belong to exactly one interval. The text leaves the choice unresolved. -/
namespace Talmud.TheTwoStartingPointsOnTheRamp
open Catalog

def words : List String := ["או", "דילמא", "בר", "מאמה", "יסוד", "ואמה", "סובב", "תיקו"]

abbrev interval962 (offset distance : Nat) := offset ≤ distance ∧ distance < offset + 4

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["או", "דילמא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["או", "דילמא", "בר", "מאמה", "יסוד", "ואמה", "סובב"]) ∧
    (interval962 0 d ∧ interval962 (1+1) d ↔ 2 ≤ d ∧ d < 4) := by
  refine ⟨by decide, ?_⟩
  unfold interval962
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 3 = ["ואמה", "סובב", "תיקו"]) ∧
    ((interval962 0 d ∧ ¬ interval962 2 d) ∨ (interval962 2 d ∧ ¬ interval962 0 d) ↔ d < 2 ∨ (4 ≤ d ∧ d < 6)) := by
  refine ⟨by decide, ?_⟩
  unfold interval962
  omega

end Talmud.TheTwoStartingPointsOnTheRamp
