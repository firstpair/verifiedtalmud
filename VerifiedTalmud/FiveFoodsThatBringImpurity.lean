import VerifiedTalmud.Catalog
/-! 18a:17. Five foods; the paragraph names the first, garlic, and the rest follow in the next paragraph. Counting garlic as one leaves four more. It includes those foods: they are withheld from him on the night before Yom Kippur. The flags mark a food that brings impurity and that it is the night before. -/
namespace Talmud.FiveFoodsThatBringImpurity
open Catalog

def words : List String := ["ולא", "כל", "דברים", "המביאין", "לידי", "טומאה", "לאתויי", "מאי", "לאתויי", "הא", "דת\"ר", "חמשה", "דברים", "מביאים", "את", "האדם", "לידי", "טומאה", "ואלו", "הן", "השום"]

abbrev listed (garlic others : Nat) : Nat := garlic + others
abbrev withheld (bringsImpurity nightBefore : Bool) : Bool := bringsImpurity && nightBefore

theorem textualCase (g o : Nat) :
    ((words.drop 11).take 7 = ["חמשה", "דברים", "מביאים", "את", "האדם", "לידי", "טומאה"]) ∧
    (g = 1 → o = 4 → listed g o = 5) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

theorem consequence (n : Bool) :
    ((words.drop 0).take 6 = ["ולא", "כל", "דברים", "המביאין", "לידי", "טומאה"]) ∧
    (withheld true n = n ∧ withheld false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FiveFoodsThatBringImpurity
