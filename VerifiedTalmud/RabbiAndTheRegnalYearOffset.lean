import VerifiedTalmud.Catalog
/-! 164b:5–6. Extend the two regnal examples by a common one-year offset. The labels change but all elapsed differences between pairs of dates are preserved. A document label that looks later than the current year but decodes to a date no later than that year must be exactly one ahead. -/
namespace Talmud.RabbiAndTheRegnalYearOffset
open Catalog

def paragraph5 : List String := ["ומי", "בקי", "רבי", "במקושר", "והא", "ההוא", "מקושר", "דאתא", "לקמיה", "דרבי", "ואמר", "רבי", "שטר", "מאוחר", "זה", "וא\"ל", "זונין", "לרבי", "כך", "מנהגה", "של", "אומה", "זו", "מלך", "שנה", "מונין", "לו", "שתים", "שתים", "מונין", "לו", "שלש"]
def paragraph6 : List String := ["בתר", "דשמעה", "מזונין", "סברה"]

def words : List String := paragraph5 ++ paragraph6
def written (elapsed : Nat) := elapsed+1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 2 = ["רבי", "שטר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 3 = ["שטר", "מאוחר", "זה"] ∧
     (words.drop 23).take 5 = ["מלך", "שנה", "מונין", "לו", "שתים"] ∧
     (words.drop 28).take 4 = ["שתים", "מונין", "לו", "שלש"]) ∧
    (written a - written b = a - b ∧ (written a < written b ↔ a < b)) := by
  refine ⟨by decide, ?_⟩
  unfold written
  omega

theorem consequence (today d : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 5 = ["כך", "מנהגה", "של", "אומה", "זו"] ∧
     (words.drop 32).take 4 = ["בתר", "דשמעה", "מזונין", "סברה"]) ∧
    ((today < written d ∧ d ≤ today) ↔ d = today) := by
  refine ⟨by decide, ?_⟩
  unfold written
  omega

end Talmud.RabbiAndTheRegnalYearOffset
