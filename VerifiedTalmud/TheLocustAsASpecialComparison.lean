import VerifiedTalmud.Catalog
/-! 51a:2–4. Give the locust both general resemblance and the specific feature invoked by the reply. Vary the authority. Consider a comparison that lacks the particular feature cited for the locust. This tests the inference only. -/
namespace Talmud.TheLocustAsASpecialComparison
open Catalog

def paragraph2 : List String := ["לימא", "כתנאי", "שחט", "לה", "חגב", "ר'", "יהודה", "מחייב", "וחכמים", "פוטרים"]
def paragraph3 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "אמרינן", "כעין", "זביחה", "ומר", "סבר", "לא", "אמרינן", "כעין", "זביחה", "אלא", "כעין", "פנים"]
def paragraph4 : List String := ["לא", "דכ\"ע", "לא", "אמרינן", "כעין", "זביחה", "אלא", "כעין", "פנים", "בעינן", "ושאני", "חגב", "הואיל", "וצוארו", "דומה", "לצואר", "בהמה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev firstReading (yehuda resembles : Bool) := yehuda && resembles
abbrev secondReading (yehuda specific : Bool) := yehuda && specific

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 8 = ["שחט", "לה", "חגב", "ר'", "יהודה", "מחייב", "וחכמים", "פוטרים"] ∧
     (words.drop 16).take 3 = ["אמרינן", "כעין", "זביחה"]) ∧
    (firstReading y true = secondReading y true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 6 = ["לא", "דכ\"ע", "לא", "אמרינן", "כעין", "זביחה"] ∧
     (words.drop 38).take 7 = ["ושאני", "חגב", "הואיל", "וצוארו", "דומה", "לצואר", "בהמה"]) ∧
    ((firstReading y true ≠ secondReading y false) ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TheLocustAsASpecialComparison
