import VerifiedTalmud.Catalog
/-! 11b:2. The first direction permits the surplus to become a burnt offering. The reversed clause expressly negates that relationship. Treat the a fortiori argument as a challenge. It fails exactly if the first change of designation invalidates while the reverse change does not. -/
namespace Talmud.TheReversedOfferingInference
open Catalog

def words : List String := ["ומה", "חטאת", "שמותרה", "בא", "עולה", "שחטה", "לשם", "עולה", "פסולה", "עולה", "שאין", "מותרה", "בא", "חטאת", "שחטה", "לשם", "חטאת", "אינו", "דין", "שתהא", "פסולה"]

abbrev surplus159 := (words.drop 1).take 4
abbrev proposed159 (firstInvalid reverseInvalid : Bool) := firstInvalid = true → reverseInvalid = true

theorem textualCase  :
    ((words.drop 1).take 4 = ["חטאת", "שמותרה", "בא", "עולה"] ∧
     (words.drop 9).take 5 = ["עולה", "שאין", "מותרה", "בא", "חטאת"]) ∧
    (surplus159 = ["חטאת","שמותרה","בא","עולה"] ∧ (words.drop 9).take 5 = ["עולה","שאין","מותרה","בא","חטאת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 5).take 4 = ["שחטה", "לשם", "עולה", "פסולה"] ∧
     (words.drop 14).take 7 = ["שחטה", "לשם", "חטאת", "אינו", "דין", "שתהא", "פסולה"]) ∧
    (¬ proposed159 a b ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheReversedOfferingInference
