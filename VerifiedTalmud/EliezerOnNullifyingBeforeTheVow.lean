import VerifiedTalmud.Catalog
/-! 75b:4–5. He cannot nullify his own vows after vowing yet can before; he can nullify his wife’s after she vows, so all the more before. The flags mark his own vow and a nullification before the vow. The Gemara asks whether his wife’s vows are like his own: just as his do not take effect once nullified in advance, neither do hers. The first flag marks advance nullification, the second a wife’s vow. -/
namespace Talmud.EliezerOnNullifyingBeforeTheVow
open Catalog

def paragraph4 : List String := ["ת\"ש", "אמר", "להן", "ר\"א", "ומה", "במקום", "שאין", "מיפר", "נדרי", "עצמו", "משנדר", "מיפר", "נדרי", "עצמו", "עד", "שלא", "ידור", "מקום", "שמפר", "נדרי", "אשתו", "משתדור", "אינו", "דין", "שיפר", "נדרי", "אשתו", "עד", "שלא", "תדור"]
def paragraph5 : List String := ["מאי", "לאו", "דאשתו", "דומיא", "דיליה", "מה", "[הוא]", "דלא", "חיילין", "אף", "אשתו", "נמי", "דלא", "חיילין", "לא", "הא", "כדאיתא", "והא", "כדאיתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev nullifies (ownVow beforeVow : Bool) : Bool := beforeVow || !ownVow
abbrev takesEffect (nullifiedInAdvance isWife : Bool) : Bool := !nullifiedInAdvance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 13 = ["מקום", "שמפר", "נדרי", "אשתו", "משתדור", "אינו", "דין", "שיפר", "נדרי", "אשתו", "עד", "שלא", "תדור"]) ∧
    (nullifies true true = true ∧ nullifies true false = false ∧ nullifies false false = true ∧ nullifies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 5 = ["אף", "אשתו", "נמי", "דלא", "חיילין"]) ∧
    (takesEffect true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EliezerOnNullifyingBeforeTheVow
