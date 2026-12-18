import VerifiedTalmud.Catalog
/-! 86b:11. Count the transgressions. Not forgiven. -/
namespace Talmud.ThreeTimesForgiven
open Catalog

def words : List String := ["מאי", "ואומר", "וכי", "תימא", "הני", "מילי", "בציבור", "אבל", "ביחיד", "לא", "ת\"ש", "הן", "כל", "אלה", "יפעל", "אל", "פעמים", "שלש", "עם", "גבר", "מכאן", "ואילך", "אין", "מוחלין", "לו", "שנאמר", "על", "שלשה", "פשעי", "ישראל", "ועל", "ארבעה", "לא", "אשיבנו"]

abbrev forgiven2588 (times : Nat) : Bool := times ≤ 3

theorem textualCase  :
    ((words.drop 11).take 9 = ["הן", "כל", "אלה", "יפעל", "אל", "פעמים", "שלש", "עם", "גבר"]) ∧
    (forgiven2588 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["מכאן", "ואילך", "אין", "מוחלין", "לו"]) ∧
    (forgiven2588 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTimesForgiven
