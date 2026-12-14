import VerifiedTalmud.Catalog
/-! 35a:11–13. The first flag marks a kick given during the chase and the second the other version of his statement. In the second version even a kick after the chase qualifies, because he recalls his pain. -/
namespace Talmud.KickedDuringTheChase
open Catalog

def paragraph11 : List String := ["גמ׳", "א\"ר", "פפא", "לא", "שנו", "אלא", "שבעטו", "בשעת", "רדיפה", "אבל", "לאחר", "רדיפה", "לא", "פשיטא"]
def paragraph12 : List String := ["מהו", "דתימא", "צעריה", "הוא", "דמדכר", "קמ\"ל"]
def paragraph13 : List String := ["איכא", "דאמרי", "אמר", "רב", "פפא", "לא", "תימא", "בשעת", "רדיפה", "אין", "אבל", "שלא", "בשעת", "רדיפה", "לא", "אלא", "אפילו", "לאחר", "רדיפה", "נמי", "מאי", "טעמא", "צעריה", "דמדכר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev slaughtered (duringChase secondVersion : Bool) := duringChase || secondVersion

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 10 = ["לא", "שנו", "אלא", "שבעטו", "בשעת", "רדיפה", "אבל", "לאחר", "רדיפה", "לא"]) ∧
    (slaughtered d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 35).take 5 = ["אלא", "אפילו", "לאחר", "רדיפה", "נמי"]) ∧
    (slaughtered d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.KickedDuringTheChase
