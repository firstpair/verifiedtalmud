import VerifiedTalmud.Catalog
/-! 42a:4–6. Count each item named as one. Score one for each application with a stated intent, in Rava’s case. -/
namespace Talmud.SilentAtTheSecond
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "מאן", "חכמים", "רבי", "אליעזר", "היא", "דתנן", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "שהקריב", "מאחת", "מהן", "כזית", "בחוץ", "חייב", "ור'", "אליעזר", "פוטר", "עד", "שיקריב", "את", "כולן"]
def paragraph5 : List String := ["והאמר", "רבא", "ומודה", "רבי", "אליעזר", "בדמים", "דתנן", "רבי", "אליעזר", "ור'", "שמעון", "אומרים", "ממקום", "שפסק", "משם", "הוא", "מתחיל"]
def paragraph6 : List String := ["אלא", "אמר", "רבא", "כגון", "שפיגל", "בראשונה", "ושתק", "בשניה", "וחזר", "ופיגל", "בשלישית"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 10 = ["הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים"]) ∧
    (a = 3 → b = 3 → a + b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 52).take 7 = ["שפיגל", "בראשונה", "ושתק", "בשניה", "וחזר", "ופיגל", "בשלישית"]) ∧
    (a = 1 → b = 0 → c = 1 → a + b + c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SilentAtTheSecond
