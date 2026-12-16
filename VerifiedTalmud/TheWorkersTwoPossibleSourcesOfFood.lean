import VerifiedTalmud.Catalog
/-! 93a:4. The same eating formula follows the possessive expression in one view and the heavenly grant in the other. Model the contrast by assuming a personal heavenly allowance cannot be assigned while a worker’s own entitlement can be assigned by agreement. -/
namespace Talmud.TheWorkersTwoPossibleSourcesOfFood
open Catalog

def words : List String := ["דכוותיה", "גבי", "בהמתו", "תבן", "נקוץ", "לה", "אלא", "בהא", "קמיפלגי", "דמר", "סבר", "משלו", "הוא", "אוכל", "ומר", "סבר", "משל", "שמים", "הוא", "אוכל:"]

abbrev transfer160 (owns agrees : Bool) := owns && agrees

theorem textualCase  :
    ((words.drop 6).take 14 = ["אלא", "בהא", "קמיפלגי", "דמר", "סבר", "משלו", "הוא", "אוכל", "ומר", "סבר", "משל", "שמים", "הוא", "אוכל:"]) ∧
    ((words.drop 11).take 3 = ["משלו","הוא","אוכל"] ∧ (words.drop 16).take 2 = ["משל","שמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 11).take 3 = ["משלו", "הוא", "אוכל"] ∧
     (words.drop 16).take 4 = ["משל", "שמים", "הוא", "אוכל:"]) ∧
    (transfer160 true a ≠ transfer160 false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheWorkersTwoPossibleSourcesOfFood
