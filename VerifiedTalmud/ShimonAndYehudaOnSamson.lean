import VerifiedTalmud.Catalog
/-! 4b:3–5. Test whether the case is reached under an effective vow, assuming either advance permission or an event already past. An ineffective vow cannot yield an instance under that vow. If the cases are both phrased after the event, the event condition is already true. Under this model the resulting observation cannot recover the permission that applied earlier. -/
namespace Talmud.ShimonAndYehudaOnSamson
open Catalog

def paragraph3 : List String := ["מני", "מתני'", "לא", "רבי", "יהודה", "ולא", "ר\"ש", "דתניא", "ר'", "יהודה", "אומר", "נזיר", "שמשון", "מותר", "ליטמא", "למתים", "שכן", "מצינו", "בשמשון", "שנטמא", "ר\"ש", "אומר", "האומר", "נזיר", "שמשון", "לא", "אמר", "כלום", "שלא", "מצינו", "בשמשון", "שיצאת", "נזירות", "מפיו"]
def paragraph4 : List String := ["מני", "אי", "ר'", "יהודה", "האמר", "אפילו", "לכתחילה", "ומתניתין", "קתני", "אם", "נטמא", "אי", "ר'", "שמעון", "האמר", "לא", "חיילא", "עליה", "נזירות", "כלל"]
def paragraph5 : List String := ["לעולם", "ר'", "יהודה", "היא", "ואיידי", "דקתני", "גבי", "נזיר", "עולם", "אם", "נטמא", "תנא", "נמי", "גבי", "נזיר", "שמשון", "אם", "נטמא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def considered (effective permits happened : Bool) := effective && (permits || happened)

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 12).take 1 = ["שמשון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 47).take 1 = ["שמעון"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «samson» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 4 = ["שכן", "מצינו", "בשמשון", "שנטמא"] ∧
     (words.drop 25).take 3 = ["לא", "אמר", "כלום"] ∧
     (words.drop 49).take 5 = ["לא", "חיילא", "עליה", "נזירות", "כלל"]) ∧
    (considered true p h ≠ considered false p h ↔ p = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence  :
    (inPassage «samson» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 60).take 5 = ["גבי", "נזיר", "עולם", "אם", "נטמא"] ∧
     (words.drop 67).take 5 = ["גבי", "נזיר", "שמשון", "אם", "נטמא"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ p, f (considered true p true) = p) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.ShimonAndYehudaOnSamson
