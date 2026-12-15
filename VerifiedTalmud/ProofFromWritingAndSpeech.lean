import VerifiedTalmud.Catalog
/-! 24a:1–4. In the case requiring the declaration, separate writing and signing as two necessary components. Assign the two outer clauses abroad and the middle one to the Land. Require oral attestation only abroad. -/
namespace Talmud.ProofFromWritingAndSpeech
open Catalog

def paragraph1 : List String := ["וממקום", "שבאת", "מה", "להלן", "צריכות", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם", "אף", "היא", "צריכה", "שתאמר", "בפני", "נכתב", "ובפני", "נחתם"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "האשה", "עצמה", "מביאה", "גיטה", "ובלבד", "שתהא", "צריכה", "לומר", "כו'", "ש\"מ"]
def paragraph3 : List String := ["ורב", "יוסף", "רישא", "וסיפא", "בחוצה", "לארץ", "מציעתא", "בארץ", "אין", "רישא", "וסיפא", "בחו\"ל", "מציעתא", "בארץ"]
def paragraph4 : List String := ["ממאי", "מדקתני", "מה", "בין", "גט", "למיתה", "שהכתב", "מוכיח", "ולא", "קתני", "שהכתב", "ופה", "מוכיח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev attested (written signed : Bool) := written && signed
abbrev abroad := [true,false,true]
abbrev writingAlone := abroad.map Bool.not

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["רב", "אשי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 8 = ["אף", "היא", "צריכה", "שתאמר", "בפני", "נכתב", "ובפני", "נחתם"] ∧
     (words.drop 18).take 6 = ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא"]) ∧
    (attested w (!w) = false ∧ attested true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 35).take 8 = ["ורב", "יוסף", "רישא", "וסיפא", "בחוצה", "לארץ", "מציעתא", "בארץ"] ∧
     (words.drop 55).take 7 = ["שהכתב", "מוכיח", "ולא", "קתני", "שהכתב", "ופה", "מוכיח:"]) ∧
    (writingAlone = [false,true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProofFromWritingAndSpeech
