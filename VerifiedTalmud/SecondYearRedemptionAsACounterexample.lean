import VerifiedTalmud.Catalog
/-! 21a:8. The three flags follow Ravina’s example in the order of timing, borrowing and partial redemption. Follow the supplied reading in which the negative governs both further permissions. -/
namespace Talmud.SecondYearRedemptionAsACounterexample
open Catalog

def words : List String := ["א\"ל", "רבינא", "משום", "דאיכא", "למימר", "עבד", "עברי", "הנמכר", "לעובד", "כוכבים", "יוכיח", "שיפה", "כחו", "ליגאל", "בשנה", "שניה", "ואין", "לוה", "וגואל", "וגואל", "לחצאין"]

abbrev example59 := (true,false,false)
abbrev implication59 (right : Bool) := example59.1 = true → right = true

theorem textualCase  :
    ((words.drop 5).take 6 = ["עבד", "עברי", "הנמכר", "לעובד", "כוכבים", "יוכיח"] ∧
     (words.drop 11).take 8 = ["שיפה", "כחו", "ליגאל", "בשנה", "שניה", "ואין", "לוה", "וגואל"]) ∧
    (example59.1 = true ∧ ¬ implication59 example59.2.1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["ואין", "לוה", "וגואל", "וגואל", "לחצאין"]) ∧
    (¬ implication59 (example59.2.1 || example59.2.2)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondYearRedemptionAsACounterexample
