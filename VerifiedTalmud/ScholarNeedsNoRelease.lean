import VerifiedTalmud.Catalog
/-! 20a:3–6. The first flag marks a Torah scholar and the second a request for release. The reading resolves the tension the Gemara finds in Rabbi Meir’s words. Rav Yehuda applies the second clause to an unlearned person who comes to ask. -/
namespace Talmud.ScholarNeedsNoRelease
open Catalog

def paragraph3 : List String := ["על", "כולן", "אין", "נשאלין", "להם", "ואם", "נשאלו", "עונשין", "אותן", "ומחמירין", "עליהן", "דברי", "רבי", "מאיר"]
def paragraph4 : List String := ["וחכמים", "אומרים", "פותחין", "להן", "פתח", "ממקום", "אחר", "ומלמדין", "אותן", "כדי", "שלא", "ינהגו", "קלות", "ראש", "בנדרים:"]
def paragraph5 : List String := ["גמ׳", "הא", "גופא", "קשיא", "אמרת", "אין", "נשאלין", "להן", "והדר", "תני", "אם", "נשאלו", "עונשין", "אותן", "ומחמירין", "עליהן"]
def paragraph6 : List String := ["אמר", "רב", "יהודה", "הכי", "קתני", "וכולן", "אין", "צריכין", "שאלה", "במה", "דברים", "אמורים", "בתלמיד", "חכם", "אבל", "בעם", "הארץ", "שבא", "לישאל", "עונשין", "אותו", "ומחמירין", "עליו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev penalised (scholar asked : Bool) := !scholar && asked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["מאיר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 45).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 33).take 8 = ["אמרת", "אין", "נשאלין", "להן", "והדר", "תני", "אם", "נשאלו"]) ∧
    (penalised true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 57).take 11 = ["בתלמיד", "חכם", "אבל", "בעם", "הארץ", "שבא", "לישאל", "עונשין", "אותו", "ומחמירין", "עליו"]) ∧
    (penalised s a = true ↔ s = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.ScholarNeedsNoRelease
