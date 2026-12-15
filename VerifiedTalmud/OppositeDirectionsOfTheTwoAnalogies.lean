import VerifiedTalmud.Catalog
/-! 66b:10. Order the two offerings as source and target for each comparison. The reversal concerns two different predicates and need not establish either from itself. -/
namespace Talmud.OppositeDirectionsOfTheTwoAnalogies
open Catalog

def words : List String := ["אשכחן", "תמיד", "ופסח", "דדחו", "שבת", "דדחו", "טומאה", "מנא", "לן", "אמרי", "כי", "היכי", "דיליף", "פסח", "מתמיד", "לענין", "שבת", "הכי", "נמי", "יליף", "תמיד", "מפסח", "לענין", "טומאה"]

inductive Offering63 where | daily | paschal deriving DecidableEq
open Offering63
abbrev sabbath63 := (daily,paschal)
abbrev impurity63 := (paschal,daily)

theorem textualCase  :
    ((words.drop 10).take 7 = ["כי", "היכי", "דיליף", "פסח", "מתמיד", "לענין", "שבת"] ∧
     (words.drop 17).take 7 = ["הכי", "נמי", "יליף", "תמיד", "מפסח", "לענין", "טומאה"]) ∧
    (sabbath63.swap = impurity63 ∧ sabbath63 ≠ impurity63) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Offering63) :
    ((words.drop 19).take 5 = ["יליף", "תמיד", "מפסח", "לענין", "טומאה"]) ∧
    (¬ (sabbath63.1 = x ∧ impurity63.1 = x)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OppositeDirectionsOfTheTwoAnalogies
