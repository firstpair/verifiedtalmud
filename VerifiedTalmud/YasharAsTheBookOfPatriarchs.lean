import VerifiedTalmud.Catalog
/-! 25a:1–2. The flags mark the book of the patriarchs and their name “upright”. Rabbi Ḥiyya bar Abba, citing Rabbi Yoḥanan, identifies it with Genesis. The flags mark the sun standing still and its doing so for Joshua, Ephraim’s descendant. -/
namespace Talmud.YasharAsTheBookOfPatriarchs
open Catalog

def paragraph1 : List String := ["(יהושע", "י,", "יג)", "וידום", "השמש", "וירח", "עמד", "עד", "יקום", "גוי", "אויביו", "הלא", "היא", "כתובה", "על", "ספר", "הישר", "מאי", "ספר", "הישר", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "זה", "ספר", "אברהם", "יצחק", "ויעקב", "שנקראו", "ישרים", "שנא'", "(במדבר", "כג,", "י)", "תמות", "נפשי", "מות", "ישרים"]
def paragraph2 : List String := ["והיכא", "רמיזא", "(בראשית", "מח,", "יט)", "וזרעו", "יהיה", "מלא", "הגוים", "[אימתי", "יהיה", "מלא", "הגוים]", "בשעה", "שעמדה", "לו", "חמה", "ליהושע", "(יהושע", "י,", "יג)", "ויעמד", "השמש", "בחצי", "השמים", "ולא", "אץ", "לבוא", "כיום", "תמים"]

def words : List String := paragraph1 ++ paragraph2
abbrev bookOfYashar (patriarchs calledUpright : Bool) := patriarchs && calledUpright
abbrev fillsNations (sunStood forJoshua : Bool) := sunStood && forJoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 21).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["יוחנן", "זה"]) else
  if p = «abraham» then decide ((words.drop 28).take 2 = ["אברהם", "יצחק"]) else
  if p = «isaac» then decide ((words.drop 29).take 2 = ["יצחק", "ויעקב"]) else
  if p = «jacob» then decide ((words.drop 30).take 2 = ["ויעקב", "שנקראו"]) else
  if p = «joshua» then decide ((words.drop 58).take 1 = ["ליהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 26).take 7 = ["זה", "ספר", "אברהם", "יצחק", "ויעקב", "שנקראו", "ישרים"]) ∧
    (bookOfYashar true true = true ∧ bookOfYashar p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 54).take 5 = ["בשעה", "שעמדה", "לו", "חמה", "ליהושע"]) ∧
    (fillsNations true true = true ∧ fillsNations false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.YasharAsTheBookOfPatriarchs
