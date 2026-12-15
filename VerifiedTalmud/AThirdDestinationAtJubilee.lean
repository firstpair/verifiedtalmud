import VerifiedTalmud.Catalog
/-! 33a:12. Fix the case of consecration followed by redemption by another. Compare the walled house with an ancestral field at Jubilee. The additional clause provides a third destination for the unwalled house, namely return to the original owner. -/
namespace Talmud.AThirdDestinationAtJubilee
open Catalog

def words : List String := ["למאי", "מדמית", "ליה", "אי", "לבתי", "ערי", "חומה", "מדמית", "ליה", "איחליט", "ליה", "ללוקח", "אי", "לשדה", "אחוזה", "מדמית", "לכהנים", "נפקא", "להכי", "אצטריך", "וביובל", "יצא"]

inductive Recipient where | buyer | priests | owner deriving DecidableEq
open Recipient
abbrev analogy (walled : Bool) := if walled then buyer else priests

theorem textualCase  :
    ((words.drop 3).take 9 = ["אי", "לבתי", "ערי", "חומה", "מדמית", "ליה", "איחליט", "ליה", "ללוקח"] ∧
     (words.drop 12).take 6 = ["אי", "לשדה", "אחוזה", "מדמית", "לכהנים", "נפקא"]) ∧
    (analogy true ≠ analogy false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 18).take 4 = ["להכי", "אצטריך", "וביובל", "יצא"]) ∧
    (analogy w ≠ owner) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AThirdDestinationAtJubilee
