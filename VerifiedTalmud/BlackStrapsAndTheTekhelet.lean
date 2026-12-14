import VerifiedTalmud.Catalog
/-! 35a:6–7. The flags mark red straps and straps of the same kind as the phylacteries. Green, black or white are allowed; red is not, for disgrace and “something else”. The Gemara then reconciles this with black straps being a halakha from Sinai. The flags mark that he saw it and that it was improper. He would have objected had he seen it; his silence shows only that he did not see it. -/
namespace Talmud.BlackStrapsAndTheTekhelet
open Catalog

def paragraph6 : List String := ["א\"ר", "יצחק", "רצועות", "שחורות", "הלכה", "למשה", "מסיני", "מיתיבי", "תפילין", "אין", "קושרין", "אותן", "אלא", "במינן", "בין", "ירוקות", "בין", "שחורות", "בין", "לבנות", "אדומות", "לא", "יעשה", "מפני", "גנאי", "ודבר", "אחר"]
def paragraph7 : List String := ["א\"ר", "יהודה", "מעשה", "בתלמידו", "של", "ר\"ע", "שהיה", "קושר", "תפיליו", "בלשונות", "של", "תכלת", "ולא", "אמר", "לו", "דבר", "איפשר", "אותו", "צדיק", "ראה", "תלמידו", "ולא", "מיחה", "בו", "אמר", "לו", "הן", "לא", "ראה", "אותו", "ואם", "ראה", "אותו", "לא", "היה", "מניחו"]

def words : List String := paragraph6 ++ paragraph7
abbrev strapOk (red sameKind : Bool) : Bool := sameKind && !red
abbrev wouldProtest (saw improper : Bool) : Bool := saw && improper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["יצחק", "רצועות"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 2 = ["יהודה", "מעשה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 2 = ["ר\"ע", "שהיה"]) else
  false

theorem textualCase (r k : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["אין", "קושרין", "אותן", "אלא", "במינן"]) ∧
    (strapOk r k = true ↔ k = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 54).take 9 = ["לא", "ראה", "אותו", "ואם", "ראה", "אותו", "לא", "היה", "מניחו"]) ∧
    (wouldProtest false i = false ∧ (wouldProtest true i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BlackStrapsAndTheTekhelet
