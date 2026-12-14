import VerifiedTalmud.Catalog
/-! 11a:9–10. Model the opening at majority and the closure after an interval without protest. No numerical duration is assumed. With majority reached, waiting through a silent interval closes the opportunity that existed immediately beforehand. -/
namespace Talmud.JosephMajorityProtest
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יוסף", "הגדילו", "יכולין", "למחות", "איתיביה", "אביי", "הגיורת", "והשבויה", "והשפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד", "כתובתן", "מאתים", "ואי", "ס\"ד", "הגדילו", "יכולין", "למחות", "יהבינן", "לה", "כתובה", "דאזלה", "ואכלה", "בגיותה"]
def paragraph10 : List String := ["לכי", "גדלה", "לכי", "גדלה", "נמי", "ממחייא", "ונפקא", "כיון", "שהגדילה", "שעה", "אחת", "ולא", "מיחתה", "שוב", "אינה", "יכולה", "למחות"]

def words : List String := paragraph9 ++ paragraph10
abbrev opportunity (grown silentInterval : Bool) := grown && !silentInterval

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "יוסף", "הגדילו", "יכולין", "למחות"] ∧
     (words.drop 40).take 10 = ["כיון", "שהגדילה", "שעה", "אחת", "ולא", "מיחתה", "שוב", "אינה", "יכולה", "למחות"]) ∧
    (opportunity g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 2 = ["איתיביה", "אביי"] ∧
     (words.drop 33).take 2 = ["לכי", "גדלה"] ∧
     (words.drop 46).take 4 = ["שוב", "אינה", "יכולה", "למחות"]) ∧
    (opportunity true s ≠ opportunity true true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JosephMajorityProtest
