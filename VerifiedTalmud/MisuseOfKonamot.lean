import VerifiedTalmud.Catalog
/-! 35a:4–5. Record the direction of the question as stated. The answer compares konam vows to consecrated property. The third flag marks that comparison. -/
namespace Talmud.MisuseOfKonamot
open Catalog

def paragraph4 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "יש", "מעילה", "בקונמות", "או", "לא"]
def paragraph5 : List String := ["אמר", "ליה", "תניתוה", "מקום", "שנוטלין", "עליה", "שכר", "תיפול", "הנאה", "להקדש", "למימרא", "כי", "הקדש", "מה", "הקדש", "יש", "בו", "מעילה", "אף", "קונמות", "יש", "בהן", "מעילה"]

def words : List String := paragraph4 ++ paragraph5
abbrev askedOf (p : Person) : Option Person := if p = «rava» then some «rav-nachman-b-yaakov» else none
abbrev misuse (consecrated konam konamLikeConsecrated : Bool) := consecrated || (konam && konamLikeConsecrated)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["בעא", "מיניה", "רבא", "מרב", "נחמן"]) ∧
    (askedOf «rava» = some «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 5 = ["אף", "קונמות", "יש", "בהן", "מעילה"]) ∧
    (misuse false true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MisuseOfKonamot
