import VerifiedTalmud.Catalog
/-! 106a:16. Flags indicate diners capable of reciting the blessing for themselves. One knowledgeable diner recites and the other fulfills the obligation through that recitation. Leave the case of two unlearned diners undecided. -/
namespace Talmud.TwoDinersAndIndependentBlessings
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "שנים", "שאכלו", "מצוה", "ליחלק", "במה", "דברים", "אמורים", "שהיו", "שניהם", "סופרים", "אבל", "אחד", "סופר", "ואחד", "בור", "סופר", "מברך", "ובור", "יוצא"]

abbrev speakers56 (a b : Bool) := (if a then 1 else 0) + (if b then 1 else 0)

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 4 = ["שנים", "שאכלו", "מצוה", "ליחלק"] ∧
     (words.drop 10).take 3 = ["שהיו", "שניהם", "סופרים"]) ∧
    (speakers56 a b = 2 ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 13).take 9 = ["אבל", "אחד", "סופר", "ואחד", "בור", "סופר", "מברך", "ובור", "יוצא"]) ∧
    (a ≠ b → speakers56 a b = 1 ∧ speakers56 b a = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDinersAndIndependentBlessings
