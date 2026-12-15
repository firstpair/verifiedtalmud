import VerifiedTalmud.Catalog
/-! 3b:15–17. First flag: God’s name is used; second: the use is improper (a curse, a false or a vain oath). The “wondrous” plagues of the verse are identified as lashes. The same flags. The Torah explicitly prescribes an oath of the Lord between bailee and owner, so a true oath is permitted. -/
namespace Talmud.CursingAnotherWithTheName
open Catalog

def paragraph15 : List String := ["המקלל", "את", "חבירו", "בשם", "מנלן", "א\"ר", "אלעזר", "א\"ר", "אושעיא", "אמר", "קרא", "(דברים", "כח,", "נח)", "אם", "לא", "תשמר", "וכתיב", "(דברים", "כח,", "נט)", "והפלא", "ה'", "את", "מכותך", "הפלאה", "זו", "איני", "יודע", "מהו", "כשהוא", "אומר", "(דברים", "כה,", "ב)", "והפילו", "השופט", "והכהו", "לפניו", "הוי", "אומר", "הפלאה", "זו", "מלקות"]
def paragraph16 : List String := ["אימר", "אפילו", "שבועת", "אמת", "בהדיא", "כתיב", "(שמות", "כב,", "י)", "שבועת", "ה'", "תהיה", "בין", "שניהם"]
def paragraph17 : List String := ["אימר", "הני", "מילי", "לפייס", "את", "חבירו", "אבל", "מילקא", "לילקי", "לא", "מצית", "אמרת", "דהכתיב", "(דברים", "ו,", "יג)", "ובשמו", "תשבע"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev flogged (usesName improperOath : Bool) : Bool := usesName && improperOath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 8).take 1 = ["אושעיא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 39).take 5 = ["הוי", "אומר", "הפלאה", "זו", "מלקות"]) ∧
    (flogged true true = true ∧ flogged false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 53).take 5 = ["שבועת", "ה'", "תהיה", "בין", "שניהם"]) ∧
    (flogged true false = false ∧ flogged u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CursingAnotherWithTheName
