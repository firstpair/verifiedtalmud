import VerifiedTalmud.Catalog
/-! 90b:1. In shekels the doubled twenty-five becomes fifty. Adding ten yields sixty or 240 dinars. The outside sixth is one fifth of the starting quantity. The equivalence also covers indivisible units. -/
namespace Talmud.TheExternalSixthOfTheManeh
open Catalog

def words : List String := ["מנה", "מאתן", "וארבעין", "הוו", "אלא", "שמע", "מינה", "תלת", "ש\"מ", "מנה", "של", "קדש", "כפול", "היה", "ושמע", "מינה", "מוסיפין", "על", "המדות", "ואין", "מוסיפין", "יותר", "משתות", "ושמע", "מינה", "שתותא", "מלבר"]

abbrev within378 (base extra : Nat) := 6 * extra ≤ base + extra

theorem textualCase  :
    ((words.drop 0).take 4 = ["מנה", "מאתן", "וארבעין", "הוו"] ∧
     (words.drop 9).take 5 = ["מנה", "של", "קדש", "כפול", "היה"]) ∧
    (2 * 25 + 10 = 60 ∧ 60 * 4 = 240) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b d : Nat) :
    ((words.drop 19).take 4 = ["ואין", "מוסיפין", "יותר", "משתות"] ∧
     (words.drop 25).take 2 = ["שתותא", "מלבר"]) ∧
    (within378 b d ↔ 5*d ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold within378
  omega

end Talmud.TheExternalSixthOfTheManeh
