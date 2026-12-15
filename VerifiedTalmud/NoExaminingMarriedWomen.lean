import VerifiedTalmud.Catalog
/-! 42a:20–21. The flag says she is married. Married women are not examined, so as not to make them repulsive to their husbands. First flag: she is pregnant; second: she masks it by her walk. A woman hides her pregnancy so that her son will inherit from her new husband. -/
namespace Talmud.NoExaminingMarriedWomen
open Catalog

def paragraph20 : List String := ["אמר", "רב", "ספרא", "אין", "בודקין", "את", "הנשואות", "שלא", "יתגנו", "על", "בעליהן", "ונבדקה", "בהלוכה"]
def paragraph21 : List String := ["אמר", "רמי", "בר", "חמא", "אשה", "מחפה", "עצמה", "כדי", "שיירש", "בנה", "בנכסי", "בעלה"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayExamine (married : Bool) : Bool := !married
abbrev gaitReveals (pregnant masks : Bool) : Bool := pregnant && !masks

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 1).take 2 = ["רב", "ספרא"]) else
  if p = «rami-b-hama» then decide ((words.drop 14).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 3).take 8 = ["אין", "בודקין", "את", "הנשואות", "שלא", "יתגנו", "על", "בעליהן"]) ∧
    (mayExamine true = false ∧ mayExamine false = true ∧ (∀ m : Bool, mayExamine m = true → m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 17).take 8 = ["אשה", "מחפה", "עצמה", "כדי", "שיירש", "בנה", "בנכסי", "בעלה"]) ∧
    (gaitReveals true false = true ∧ gaitReveals true true = false ∧ gaitReveals false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NoExaminingMarriedWomen
