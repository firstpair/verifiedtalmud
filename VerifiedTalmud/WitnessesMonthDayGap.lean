import VerifiedTalmud.Catalog
/-! 40a:5–6. One knows that the previous month was made full and the other does not, so a gap of one day is a difference of reckoning. A gap of two days cannot come from one uncertain new moon, so the testimony is contradictory. -/
namespace Talmud.WitnessesMonthDayGap
open Catalog

def paragraph5 : List String := ["אחד", "אומר", "בשנים", "בחדש", "ואחד", "אומר", "בשלשה", "בחדש", "עדותן", "קיימת", "שזה", "יודע", "בעיבורו", "של", "חדש", "וזה", "אינו", "יודע", "בעיבורו", "של", "חדש"]
def paragraph6 : List String := ["זה", "אומר", "בשלשה", "ואחד", "אומר", "בחמשה", "עדותן", "בטילה"]

def words : List String := paragraph5 ++ paragraph6
abbrev testimonyStands (dayA dayB : Nat) : Bool := dayB ≤ dayA + 1 && dayA ≤ dayB + 1

theorem textualCase  :
    ((words.drop 0).take 10 = ["אחד", "אומר", "בשנים", "בחדש", "ואחד", "אומר", "בשלשה", "בחדש", "עדותן", "קיימת"]) ∧
    (testimonyStands 2 3 = true ∧ testimonyStands 3 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 8 = ["זה", "אומר", "בשלשה", "ואחד", "אומר", "בחמשה", "עדותן", "בטילה"]) ∧
    (testimonyStands 3 5 = false ∧ testimonyStands 3 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesMonthDayGap
