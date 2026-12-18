import VerifiedTalmud.Catalog
import VerifiedTalmud.ElazarAlternativeCitation
/-! 33a:14. Join this introductory clause to the first two words of 33b:1. The teaching gives a moral explanation in the text. Use Rabbi Elazar son of Rabbi Yosei’s phrase in 33b:1. The alternative preserves the opening and substitutes slander for the matter of tithes. Neither reading is a medical claim. -/
namespace Talmud.TwoCompletionsOfTheAskaraTeaching
open Catalog

def words : List String := ["ת\"ר", "אסכרה", "באה", "לעולם"]

abbrev continuation1720 := Talmud.ElazarAlternativeCitation.words
abbrev reading1720 (alternative : Bool) := words ++ (if alternative then (continuation1720.drop 7).take 3 else continuation1720.take 2)

theorem textualCase  :
    ((words.drop 1).take 3 = ["אסכרה", "באה", "לעולם"]) ∧
    (reading1720 false = words ++ ["על","המעשר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["אסכרה", "באה", "לעולם"]) ∧
    (reading1720 true = words ++ ["על","לשון","הרע"] ∧ reading1720 true ≠ reading1720 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCompletionsOfTheAskaraTeaching
