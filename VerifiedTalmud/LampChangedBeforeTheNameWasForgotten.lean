import VerifiedTalmud.Catalog
/-! 6b:6–7. Count the first telling and the two introduced by “some say”. The versions differ on who changed the use of the lamp and who objected, so only Raḥava, who appears in all of them, and Rav Yehuda, whose synagogue it was, are named. Sha’azrak the donor has no catalog entry. The first flag records that the donor may still turn up; the second that his name has been forgotten. The one who changed the lamp held he was not around; the objector held he sometimes comes. -/
namespace Talmud.LampChangedBeforeTheNameWasForgotten
open Catalog

def paragraph6 : List String := ["שעזרק", "טייעא", "אינדב", "שרגא", "לבי", "כנישתא", "דרב", "יהודה", "שנייה", "רחבא", "ואיקפד", "רבא", "איכא", "דאמרי", "שנייה", "רבא", "ואיקפד", "רחבא", "וא\"ד", "שנייה", "חזני", "דפומבדיתא", "ואיקפד", "רחבא", "ואיקפד", "רבה"]
def paragraph7 : List String := ["מאן", "דשנייה", "סבר", "דלא", "שכיח", "ומאן", "דאיקפד", "סבר", "זמנין", "דמקרי", "ואתי:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayChange (donorComes nameForgotten : Bool) := nameForgotten || !donorComes

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 8).take 2 = ["שנייה", "רחבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (first others : Nat) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 6 = ["איכא", "דאמרי", "שנייה", "רבא", "ואיקפד", "רחבא"]) ∧
    (first = 1 → others = 2 → first + others = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 31).take 5 = ["ומאן", "דאיקפד", "סבר", "זמנין", "דמקרי"]) ∧
    (mayChange c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LampChangedBeforeTheNameWasForgotten
