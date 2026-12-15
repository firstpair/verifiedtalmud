import VerifiedTalmud.Catalog
/-! 20b:9. Count one extra piece per effective separating gap in a linear arrangement. Test this requirement alone. Assume the lettering remains connected after the intervening paper is removed. Only the objection from multiple pieces is addressed. -/
namespace Talmud.IntertwinedWritingAndOneScroll
open Catalog

def words : List String := ["ותיפוק", "ליה", "(דברים", "כד,", "ג)", "דספר", "אחד", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "ספרים", "לא", "צריכא", "דמעורה"]

abbrev pieces (joined : Bool) (gaps : Nat) := if joined then 1 else gaps + 1

theorem textualCase  :
    ((words.drop 5).take 8 = ["דספר", "אחד", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "ספרים"]) ∧
    (pieces false 1 ≠ 1 ∧ pieces false 2 ≠ 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 13).take 3 = ["לא", "צריכא", "דמעורה"]) ∧
    (pieces true n = 1 ∧ (pieces false n = 1 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [pieces]

end Talmud.IntertwinedWritingAndOneScroll
