import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:8–9, 31a:10, 31a:11. Use Rava of Barnish’s question to Rav Ashi as context. Model only a designation that loses its basis with the vow. The conditional dependence is essential to this inference. In the response following Rav Pappa’s reading, distinguish a designation corresponding to intention despite a mistaken first expression from every mistaken designation. This is a proposed explanation under challenge. The continuation has complementary claims about a single approaching traveler. Making both speakers nazirites cannot be explained by requiring both predictions to be correct. -/
namespace Talmud.AnErrorOrAnEarlierExpression
open Catalog

def paragraph8 : List String := ["וסברי", "ב\"ש", "הקדש", "בטעות", "לא", "הוי", "הקדש", "והתנן", "מי", "שנדר", "בנזיר", "ונשאל", "לחכמים", "והתירו", "והיתה", "לו", "בהמה", "מופרשת", "תצא", "ותרעה", "בעדר"]
def paragraph9 : List String := ["אמרו", "ב\"ה", "לב\"ש", "אי", "אתם", "מודים", "שהקדש", "בטעות", "הוא", "ותצא", "ותרעה", "בעדר", "מכלל", "דסברי", "ב\"ש", "הקדש", "בטעות", "הוי", "הקדש"]
def paragraph10 : List String := ["אלא", "ב\"ה", "הוא", "דקא", "טעו", "סברי", "טעמייהו", "דב\"ש", "משום", "דהקדש", "בטעות", "הוי", "הקדש", "ואמרי", "להון", "ב\"ש", "לאו", "משום", "הקדש", "בטעות", "הוא", "אלא", "משום", "דאטעייה", "לדיבוריה", "קמא"]
def paragraph11 : List String := ["וסברי", "ב\"ש", "הקדש", "בטעות", "לא", "הוי", "הקדש", "תא", "שמע", "היו", "מהלכין", "בדרך"]
def context31ap7 : List String := ["א\"ל", "רבא", "מברניש", "לרב", "אשי", "האי", "הקדש", "בטעות", "הוא", "הקדש", "בכוונה", "הוא", "משום", "דאטעייה", "לדיבוריה", "קמא"]
def context31ap5 : List String := ["אמר", "רב", "פפא", "לכך", "נאמר", "ראשון", "לכשיצא", "ראשון"]
def context31bp1 : List String := ["ואחד", "בא", "כנגדן", "ואמר", "אחד", "הריני", "נזיר", "שזה", "פלוני", "ואחד", "אמר", "הריני", "נזיר", "שאין", "זה", "פלוני", "הריני", "נזיר", "שאחד", "מכם", "נזיר", "שאין", "אחד", "מכם", "נזיר", "ששניכם", "נזירים", "שכולכם", "נזירים", "בש\"א", "כולם", "נזירים"]
def context31bp2 : List String := ["והא", "הכא", "הקדש", "בטעות", "הוא", "וקתני", "כולם", "נזירים", "אמרי", "סברי", "ב\"ש", "הקדש", "בטעות", "הוי", "הקדש", "הכא", "לא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def kept (depends annulled : Bool) := !(depends && annulled)
def explained (intended earlierError : Bool) := intended && earlierError

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((context31ap7.drop 1).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((context31ap7.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rav-pappa» then decide ((context31ap5.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem animal (d a : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 5 = ["והתירו", "והיתה", "לו", "בהמה", "מופרשת"] ∧
     (words.drop 24).take 6 = ["אי", "אתם", "מודים", "שהקדש", "בטעות", "הוא"]) ∧
    (kept d a = false ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem differentGround (intent error : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 45).take 8 = ["סברי", "טעמייהו", "דב\"ש", "משום", "דהקדש", "בטעות", "הוי", "הקדש"] ∧
     (words.drop 61).take 5 = ["אלא", "משום", "דאטעייה", "לדיבוריה", "קמא"]) ∧
    (explained intent error ≠ error ↔ intent = false ∧ error = true) := by
  refine ⟨by decide, ?_⟩
  cases intent <;> cases error <;> decide

theorem travelers (p : Bool) :
    ((context31bp1.drop 3).take 13 = ["ואמר", "אחד", "הריני", "נזיר", "שזה", "פלוני", "ואחד", "אמר", "הריני", "נזיר", "שאין", "זה", "פלוני"] ∧
     (context31bp2.drop 9).take 6 = ["סברי", "ב\"ש", "הקדש", "בטעות", "הוי", "הקדש"] ∧
     (words.drop 73).take 5 = ["תא", "שמע", "היו", "מהלכין", "בדרך"]) ∧
    (¬(p = true ∧ (!p) = true) ∧ (p = true ∨ (!p) = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AnErrorOrAnEarlierExpression
