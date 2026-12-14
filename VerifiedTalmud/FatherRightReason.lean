import VerifiedTalmud.Catalog
/-! 43b:5–7. On the first reason the father’s right dates from betrothal, so it would hold even when she matured before marriage. Rabbi Yehuda concedes the opposite there, which is Rava’s objection. The flag records that the marriage contract was written while she was in his domain. -/
namespace Talmud.FatherRightReason
open Catalog

def paragraph5 : List String := ["רבי", "יהודה", "אומר", "הראשונה", "של", "אב:", "מ\"ט", "דרבי", "יהודה", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הואיל", "ומשעת", "אירוסין", "זכה", "בהן", "האב"]
def paragraph6 : List String := ["מתיב", "רבא", "רבי", "יהודה", "אומר", "הראשונה", "של", "אב", "ומודה", "רבי", "יהודה", "במארס", "את", "בתו", "כשהיא", "קטנה", "ובגרה", "ואח\"כ", "נשאת", "שאין", "לאביה", "רשות", "בה", "אמאי", "ה\"נ", "לימא", "הואיל", "ומשעת", "אירוסין", "זכה", "בהן", "האב"]
def paragraph7 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הואיל", "וברשותו", "נכתבין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev byBetrothal (_maturedBeforeMarriage : Bool) := true
abbrev byWriting (writtenInHisDomain : Bool) := writtenInHisDomain

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["ורב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["מתיב", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["הואיל", "ומשעת", "אירוסין", "זכה", "בהן", "האב"] ∧
     (words.drop 31).take 6 = ["במארס", "את", "בתו", "כשהיא", "קטנה", "ובגרה"]) ∧
    (byBetrothal m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 3 = ["הואיל", "וברשותו", "נכתבין"]) ∧
    (byWriting w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FatherRightReason
