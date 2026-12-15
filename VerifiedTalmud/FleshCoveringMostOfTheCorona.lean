import VerifiedTalmud.Catalog
/-! 137a:28–29. Flesh that covers most of the corona; parts are modeled out of 5, so 3 of 5 is most and 2 of 5 is not. The first flag marks a fleshy man, the second a valid circumcision. He is corrected for appearance’s sake. -/
namespace Talmud.FleshCoveringMostOfTheCorona
open Catalog

def paragraph28 : List String := ["מתני׳", "אלו", "הן", "ציצין", "המעכבין", "את", "המילה", "בשר", "החופה", "את", "רוב", "העטרה", "ואינו", "אוכל", "בתרומה"]
def paragraph29 : List String := ["ואם", "היה", "בעל", "בשר", "מתקנו", "מפני", "מראית", "העין"]

def words : List String := paragraph28 ++ paragraph29
abbrev invalid (coveredParts total : Nat) : Bool := decide (total < 2 * coveredParts)
abbrev fixes (fleshy validCirc : Bool) : Bool := fleshy && validCirc

theorem textualCase  :
    ((words.drop 7).take 5 = ["בשר", "החופה", "את", "רוב", "העטרה"]) ∧
    (invalid 3 5 = true ∧ invalid 2 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 19).take 4 = ["מתקנו", "מפני", "מראית", "העין"]) ∧
    (fixes true true = true ∧ fixes false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.FleshCoveringMostOfTheCorona
