import VerifiedTalmud.Catalog
/-! 26b:7–9. Abaye says the stones were dressed and brought from the start, small and large, as the verse speaks of stones of ten cubits and stones of eight cubits. First flag: the item is a bed; second: it is brought into the Temple. Abaye says it is not proper to bring beds into the Temple. -/
namespace Talmud.TenCubitStonesAndNoBeds
open Catalog

def paragraph7 : List String := ["מוקף", "רובדין", "של", "אבן", "רובדין", "מאי", "ניהו", "גזרתא", "דאצטבתא", "דסלקי", "בהו", "לאצטבתא", "ומי", "הוו", "מיפלגי", "אבנים", "והכתיב", "(מלכים", "א'", "ו", "ז)", "והבית", "בהבנותו", "אבן", "שלמה", "וגו'"]
def paragraph8 : List String := ["אמר", "אביי", "דמתקני", "ומייתי", "מעיקרא", "אבני", "זוטרתא", "ואבני", "רברבתא", "כדכתיב", "אבני", "עשר", "אמות", "ואבני", "שמונה", "אמות:"]
def paragraph9 : List String := ["זקני", "בית", "אב", "ישנים", "שם:", "ואמאי", "לעיילי", "מטות", "אמר", "אביי", "לאו", "אורח", "ארעא", "לעיולי", "מטות", "לבית", "המקדש:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev largeStone : Nat := 10
abbrev smallStone : Nat := 8
abbrev mayBring (beds intoTemple : Bool) : Bool := !(beds && intoTemple)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 36).take 5 = ["אבני", "עשר", "אמות", "ואבני", "שמונה"]) ∧
    (largeStone = 10 ∧ smallStone = 8 ∧ largeStone - smallStone = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 52).take 6 = ["לאו", "אורח", "ארעא", "לעיולי", "מטות", "לבית"]) ∧
    (mayBring true true = false ∧ mayBring false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TenCubitStonesAndNoBeds
