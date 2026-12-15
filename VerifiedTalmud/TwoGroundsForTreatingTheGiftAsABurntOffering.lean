import VerifiedTalmud.Catalog
/-! 73b:1–2. For the volunteered offering in question, the reasoning from complete dedication to Heaven is presented as independently sufficient. Keep the conclusion fixed and compare support with and without the Leviticus reading. -/
namespace Talmud.TwoGroundsForTreatingTheGiftAsABurntOffering
open Catalog

def paragraph1 : List String := ["שלמי", "העובדי", "כוכבים", "עולות", "איבעית", "אימא", "קרא", "ואיבעית", "אימא", "סברא", "איבעית", "אימא", "סברא", "עובד", "כוכבים", "לבו", "לשמים"]
def paragraph2 : List String := ["ואיבעית", "אימא", "קרא", "(ויקרא", "כב,", "יח)", "אשר", "יקריבו", "לה'", "לעולה", "כל", "דמקרבי", "עולה", "ליהוי"]

def words : List String := paragraph1 ++ paragraph2
abbrev supported (intent verse : Bool) := intent || verse

theorem textualCase (v : Bool) :
    ((words.drop 0).take 4 = ["שלמי", "העובדי", "כוכבים", "עולות"] ∧
     (words.drop 10).take 7 = ["איבעית", "אימא", "סברא", "עובד", "כוכבים", "לבו", "לשמים"]) ∧
    (supported true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (i : Bool) :
    ((words.drop 17).take 3 = ["ואיבעית", "אימא", "קרא"] ∧
     (words.drop 23).take 8 = ["אשר", "יקריבו", "לה'", "לעולה", "כל", "דמקרבי", "עולה", "ליהוי"]) ∧
    (supported i true ≠ supported i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoGroundsForTreatingTheGiftAsABurntOffering
