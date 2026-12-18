import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30a:3–4. Positions: 0 the bottom of a column, 1 the middle of a column, 2 the middle of a line. Rav’s statement, reported by Rav Giddel, was said of the middle of a line. The Rabbis permit the middle of a line as well as the middle of a column; Rav Ashi requires the middle of a line specifically, and the halakha follows him. -/
namespace Talmud.FinishingTheScrollMidLine
open Catalog

def paragraph3 : List String := ["והא", "ס\"ת", "קאמר", "בחומשין", "של", "ס\"ת", "איני", "והא\"ר", "יהושע", "בר", "אבא", "אמר", "רב", "גידל", "אמר", "רב", "לעיני", "כל", "ישראל", "באמצע", "הדף", "ההיא", "באמצע", "שיטה", "איתמר"]
def paragraph4 : List String := ["רבנן", "אמרי", "אף", "באמצע", "שיטה", "רב", "אשי", "אמר", "באמצע", "שיטה", "דווקא", "והלכתא", "באמצע", "שיטה", "דווקא"]

def words : List String := paragraph3 ++ paragraph4
abbrev finishOk (position : Nat) (ashiView : Bool) : Bool := if ashiView then position == 2 else 1 ≤ position

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 12).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["רב", "לעיני"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-abba» then decide ((paragraph3.drop 7).take 4 = ["והא\"ר", "יהושע", "בר", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-yehoshua-b-abba» = true) ∧
    ((inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 4 = ["ההיא", "באמצע", "שיטה", "איתמר"]) ∧
    (finishOk 2 a = true ∧ finishOk 0 a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (participant «rabbi-yehoshua-b-abba» = true) ∧
    ((inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 6 = ["רב", "אשי", "אמר", "באמצע", "שיטה", "דווקא"]) ∧
    (finishOk 1 true = false ∧ finishOk 1 false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FinishingTheScrollMidLine
