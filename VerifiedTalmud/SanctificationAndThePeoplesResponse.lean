import VerifiedTalmud.Catalog
/-! 24a:9. Count the declaration separately from its repetition. The people respond twice to the head of the court’s single proclamation. Under this mishnah the court proclaims either way. Number days continuously from the previous month’s beginning. The later date is the next day after day thirty. -/
namespace Talmud.SanctificationAndThePeoplesResponse
open Catalog

def words : List String := ["מתני׳", "ראש", "ב\"ד", "אומר", "מקודש", "וכל", "העם", "עונין", "אחריו", "מקודש", "מקודש", "בין", "שנראה", "בזמנו", "בין", "שלא", "נראה", "בזמנו", "מקדשין", "אותו"]

abbrev leader148 := words.take 5
abbrev people148 := (words.drop 5).take 6
abbrev day148 (timely : Bool) := if timely then 30 else 31

theorem textualCase  :
    ((words.drop 1).take 4 = ["ראש", "ב\"ד", "אומר", "מקודש"] ∧
     (words.drop 5).take 6 = ["וכל", "העם", "עונין", "אחריו", "מקודש", "מקודש"]) ∧
    ((leader148.filter (· == "מקודש")).length = 1 ∧ (people148.filter (· == "מקודש")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 11).take 9 = ["בין", "שנראה", "בזמנו", "בין", "שלא", "נראה", "בזמנו", "מקדשין", "אותו"]) ∧
    ((day148 t = 30 ∨ day148 t = 31) ∧ (day148 t = 30 ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SanctificationAndThePeoplesResponse
