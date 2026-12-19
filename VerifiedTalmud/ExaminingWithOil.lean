import VerifiedTalmud.Catalog
/-! 25b:1–2. With oil. Male or female. -/
namespace Talmud.ExaminingWithOil
open Catalog

def paragraph1 : List String := ["וטורדין", "אותו", "אלא", "בודקין", "אותו", "בשמן", "שהשמן", "רך", "ומצחצחו", "ואין", "רואין", "אלא", "בחמה"]
def paragraph2 : List String := ["כיצד", "בודקין", "אותו", "כיצד", "בודקין", "אותו", "כדאמרינן", "אלא", "במה", "בודקין", "אותו", "לידע", "אם", "זכר", "הוא", "אם", "נקבה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev withOil3575 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["אלא", "בודקין", "אותו", "בשמן"]) ∧
    (withOil3575 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 10 = ["במה", "בודקין", "אותו", "לידע", "אם", "זכר", "הוא", "אם", "נקבה", "היא"]) ∧
    (withOil3575 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminingWithOil
