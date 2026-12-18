import VerifiedTalmud.Catalog
/-! 122a:4. The first group is identified by collars and destination. Only the Beitar account specifies sixty. An absent number represents silence about the count. Both travelers’ reports mention death and burial and both groups of wives received permission to remarry. This comparison makes no general sufficiency claim. -/
namespace Talmud.TwoReportsOnTheRoad
open Catalog

def words : List String := ["ושוב", "מעשה", "בקולר", "של", "בני", "אדם", "שהיו", "מהלכין", "לאנטוכיא", "ובא", "עובד", "כוכבים", "אחד", "ואמר", "חבל", "על", "קולר", "של", "בני", "אדם", "שמתו", "וקברתים", "והשיאו", "את", "נשותיהם", "ושוב", "מעשה", "בששים", "בני", "אדם", "שהיו", "מהלכין", "לכרכום", "ביתר", "ובא", "עובד", "כוכבים", "ואמר", "חבל", "על", "ששים", "בני", "אדם", "שהיו", "מהלכין", "בדרך", "ביתר", "שמתו", "וקברתים", "והשיאו", "את", "נשותיהם:"]

inductive Party1761 where | antioch | beitar deriving DecidableEq
abbrev number1761 : Party1761 → Option Nat | .antioch => none | .beitar => some 60
abbrev granted1761 (party : Party1761) := match party with | .antioch => true | .beitar => true

theorem textualCase (p : Party1761) :
    ((words.drop 2).take 4 = ["בקולר", "של", "בני", "אדם"] ∧
     (words.drop 8).take 1 = ["לאנטוכיא"] ∧
     (words.drop 27).take 3 = ["בששים", "בני", "אדם"] ∧
     (words.drop 32).take 2 = ["לכרכום", "ביתר"]) ∧
    (number1761 p = some 60 ↔ p = .beitar) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 20).take 5 = ["שמתו", "וקברתים", "והשיאו", "את", "נשותיהם"] ∧
     (words.drop 47).take 5 = ["שמתו", "וקברתים", "והשיאו", "את", "נשותיהם:"]) ∧
    (number1761 .antioch ≠ number1761 .beitar ∧ granted1761 .antioch = granted1761 .beitar ∧ granted1761 .antioch = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsOnTheRoad
