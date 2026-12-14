import VerifiedTalmud.Catalog
/-! 30a:4–5. Shmuel validates the ruling of two judges, but they are called impudent; a court is three, so they are one short. The flags mark a written statement “we sat as three” and the record that Rav Ashi answered them. The document lacked the first but recorded the second, which the Gemara treats as decisive. -/
namespace Talmud.TwoJudgesAndRavAshisCourt
open Catalog

def paragraph4 : List String := ["ודילמא", "בית", "דין", "חצוף", "הוא", "דאמר", "שמואל", "שנים", "שדנו", "דיניהן", "דין", "אלא", "שנקראו", "ב\"ד", "חצוף", "דכתב", "ביה", "בי", "דינא", "דרבנא", "אשי"]
def paragraph5 : List String := ["ודילמא", "רבנן", "דבי", "רב", "אשי", "כשמואל", "סבירא", "להו", "דכתיב", "בו", "(ואמרנא", "ליה", "לרבנא", "אשי)", "ואמר", "לן", "רבנא", "אשי"]

def words : List String := paragraph4 ++ paragraph5
abbrev shortOf (judges : Nat) : Nat := 3 - judges
abbrev thirdShown (wroteSession wroteAshiReply : Bool) : Bool := wroteSession || wroteAshiReply

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["דאמר", "שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 37).take 2 = ["רבנא", "אשי"]) else
  false

theorem textualCase (j : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["שנים", "שדנו", "דיניהן", "דין"]) ∧
    (j = 2 → shortOf j = 1) := by
  refine ⟨by decide, ?_⟩
  unfold shortOf
  omega

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 4 = ["ואמר", "לן", "רבנא", "אשי"]) ∧
    (thirdShown false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoJudgesAndRavAshisCourt
