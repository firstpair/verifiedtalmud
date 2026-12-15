import VerifiedTalmud.Catalog
/-! 6a:5. The first flag marks two marked stones, the second signs of plowing between them; with plowing the area between them is pure, and without it impure. One stone marks impurity only beneath it; the question of the area between arises when one more stone is found, two in all. -/
namespace Talmud.MarkedStonesAndPlowing
open Catalog

def words : List String := ["ואע\"ג", "דליכא", "חורש", "והתניא", "מצא", "אבן", "אחת", "מצויינת", "תחתיה", "טמא", "שתים", "אם", "יש", "חורש", "ביניהן", "ביניהן", "טהור", "ואם", "לאו", "ביניהן", "טמא"]

abbrev betweenImpure (twoStones plowedBetween : Bool) := twoStones && !plowedBetween
abbrev stonesFound (first second : Nat) := first + second

theorem textualCase (p : Bool) :
    ((words.drop 11).take 6 = ["אם", "יש", "חורש", "ביניהן", "ביניהן", "טהור"]) ∧
    (betweenImpure true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 4).take 7 = ["מצא", "אבן", "אחת", "מצויינת", "תחתיה", "טמא", "שתים"]) ∧
    (a = 1 → b = 1 → stonesFound a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold stonesFound
  omega

end Talmud.MarkedStonesAndPlowing
