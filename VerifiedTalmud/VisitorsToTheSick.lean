import VerifiedTalmud.Catalog
/-! 113b:5. The alternatives for two and three visitors in Rav Yehuda’s report with Rav Hisda’s time restriction. -/
namespace Talmud.VisitorsToTheSick
open Catalog

def words : List String := ["וכדרב", "יהודה", "דאמר", "רב", "יהודה", "שלשה", "שנכנסו", "לבקר", "את", "החולה", "רצו", "כותבין", "רצו", "עושין", "דין", "שנים", "כותבין", "ואין", "עושין", "דין", "ואמר", "רב", "חסדא", "לא", "שנו", "אלא", "ביום"]

def named (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["רב", "חסדא"]) else
  false
def mayJudge (three daytime : Bool) := three && daytime
def mayRecord (_three : Bool) := true

theorem options (t d : Bool) :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav-chisda» = true ∧
    (words.drop 10).take 5 = ["רצו", "כותבין", "רצו", "עושין", "דין"] ∧
    (mayJudge t d = true → mayRecord t = true) := by
  cases t <;> cases d <;> decide

theorem third (d : Bool) :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav-chisda» = true ∧
    (words.drop 15).take 5 = ["שנים", "כותבין", "ואין", "עושין", "דין"] ∧
    (words.drop 23).take 4 = ["לא", "שנו", "אלא", "ביום"] ∧
    (mayJudge true d ≠ mayJudge false d ↔ d = true) := by
  cases d <;> decide

end Talmud.VisitorsToTheSick
