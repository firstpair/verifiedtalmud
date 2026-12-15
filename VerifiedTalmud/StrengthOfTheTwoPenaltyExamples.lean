import VerifiedTalmud.Catalog
/-! 118b:9. Assume for this comparison that a penalty for the lesser violation would extend to the greater. Apply the first example to Rabbi Akiva as in the aligned reading. Under the same comparison assumption, withholding the penalty even for the biblical violation determines the lesser case. -/
namespace Talmud.StrengthOfTheTwoPenaltyExamples
open Catalog

def words : List String := ["דאע\"ג", "דאיסורא", "דרבנן", "עבד", "קניס", "תנא", "גזל", "להודיעך", "כחו", "דרבי", "טרפון", "דאע\"ג", "דאיסורא", "דאורייתא", "עבד", "לא", "קניס:"]

abbrev monotonePenalty (rabbinic biblical : Bool) := rabbinic = true → biblical = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 9).take 2 = ["דרבי", "טרפון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 5 = ["דאע\"ג", "דאיסורא", "דרבנן", "עבד", "קניס"]) ∧
    (monotonePenalty true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 5).take 6 = ["תנא", "גזל", "להודיעך", "כחו", "דרבי", "טרפון"] ∧
     (words.drop 11).take 6 = ["דאע\"ג", "דאיסורא", "דאורייתא", "עבד", "לא", "קניס:"]) ∧
    (monotonePenalty r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.StrengthOfTheTwoPenaltyExamples
