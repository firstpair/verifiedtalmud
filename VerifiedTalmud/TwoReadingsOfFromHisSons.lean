import VerifiedTalmud.Catalog
import VerifiedTalmud.OilForOneTenthOfAnEphah
/-! 51b:1, 51b:6, 51b:9. Give the single-tenth parallel priority over the two- or three-tenths offerings. This continues the sentence about the rate, before the new mishna on who pays. Against the funding dispute, the objection needs the clause for a high-priestly successor. That allows Aaron’s sons in the other passage to designate ordinary priests. The first coordinate tracks this use separately from the heirs’ funding inference. Compare a bare reference to sons with the marked expression from his sons. Holding the succession application fixed, the additional wording also supports the inference concerning heirs. -/
namespace Talmud.TwoReadingsOfFromHisSons
open Catalog

def paragraph1 : List String := ["מנחה", "הבאה", "עשרון", "וכו':"]
def paragraph6 : List String := ["והאי", "הכהן", "המשיח", "להכי", "הוא", "דאתא"]
def paragraph9 : List String := ["א\"כ", "לכתוב", "קרא", "הכהן", "המשיח", "תחתיו", "בניו", "יעשה", "מאי", "מבניו", "שמעת", "מינה", "תרתי"]
def context51bp4 : List String := ["יכול", "יקריבנה", "חצאין", "ת\"ל", "אותה", "כולה", "ולא", "חציה", "דברי", "רבי", "יהודה"]
def context51bp5 : List String := ["ר\"ש", "אומר", "(ויקרא", "ו,", "יא)", "חק", "עולם", "משל", "עולם", "(ויקרא", "ו,", "טו)", "כליל", "תקטר", "שתהא", "כולה", "בהקטרה"]
def context51bp7 : List String := ["האי", "מיבעי", "ליה", "לכדתניא", "(ויקרא", "ו,", "יג)", "זה", "קרבן", "אהרן", "ובניו", "אשר", "יקריבו", "לה'", "ביום", "המשח", "אותו", "יכול", "יהו", "אהרן", "ובניו", "מקריבין", "קרבן", "אחד", "ת\"ל", "אשר", "יקריבו", "לה'", "אהרן", "בפני", "עצמו", "ובניו", "בפני", "עצמן", "בניו", "אלו", "כהנים", "הדיוטות"]
def context51ap13 : List String := ["נראה", "למי", "דומה", "דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "בעשרון", "ואין", "דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "ב'", "וג'", "עשרונים"]
def context51bp3 : List String := ["גמ׳", "ת\"ר", "כ\"ג", "שמת", "ולא", "מינו", "כהן", "אחר", "תחתיו", "מנין", "שתהא", "מנחתו", "קריבה", "משל", "יורשין", "ת\"ל", "(ויקרא", "ו,", "טו)", "והכהן", "המשיח", "תחתיו", "מבניו", "יעשה", "אותה"]
def context51bp8 : List String := ["אתה", "אומר", "כהנים", "הדיוטות", "או", "אינו", "אלא", "כהנים", "גדולים", "כשהוא", "אומר", "והכהן", "המשיח", "תחתיו", "מבניו", "הרי", "כ\"ג", "אמור", "הא", "מה", "אני", "מקיים", "בניו", "אלו", "כהנים", "הדיוטות"]
def words : List String := paragraph1 ++ paragraph6 ++ paragraph9

open OilForOneTenthOfAnEphah
def reading (successor markedSource : Bool) :=
  (successor, successor && markedSource)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context51bp4.drop 8).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context51bp5.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  if p = «aaron» then decide ((context51bp7.drop 7).take 4 = ["זה", "קרבן", "אהרן", "ובניו"]) else
  false

theorem conclusion :
    ((context51ap13.drop 3).take 7 = ["דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "בעשרון"] ∧
     (words.drop 0).take 3 = ["מנחה", "הבאה", "עשרון"]) ∧
    (rate true = 3 ∧ rate false = 2 ∧ extraOil (rate true) = extraOil (rate false) + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem otherWork (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     (context51bp3.drop 10).take 5 = ["שתהא", "מנחתו", "קריבה", "משל", "יורשין"] ∧
     (context51bp8.drop 15).take 3 = ["הרי", "כ\"ג", "אמור"] ∧
     (context51bp8.drop 22).take 4 = ["בניו", "אלו", "כהנים", "הדיוטות"] ∧
     (words.drop 4).take 6 = ["והאי", "הכהן", "המשיח", "להכי", "הוא", "דאתא"]) ∧
    ((reading s true).1 = (reading s false).1 ∧ (reading s false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem preposition (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context51bp3.drop 10).take 5 = ["שתהא", "מנחתו", "קריבה", "משל", "יורשין"] ∧
     (context51bp8.drop 15).take 3 = ["הרי", "כ\"ג", "אמור"] ∧
     (words.drop 16).take 7 = ["בניו", "יעשה", "מאי", "מבניו", "שמעת", "מינה", "תרתי"]) ∧
    (reading true m = (true,true) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoReadingsOfFromHisSons
