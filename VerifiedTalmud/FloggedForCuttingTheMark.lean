import VerifiedTalmud.Catalog
/-! 4a:6–7. The flags mark a negative commandment, one that serves as a warning for a court execution, and Rabbi Yishmael’s view. “Beware” makes cutting the mark a negative commandment, as Rabbi Avin taught in the name of Rabbi Il’a. That prohibition warns of a court execution; only Rabbi Yishmael flogs for such a prohibition, which is why the mishna was set according to him. -/
namespace Talmud.FloggedForCuttingTheMark
open Catalog

def paragraph6 : List String := ["במאי", "אוקימתא", "כר'", "ישמעאל", "ולמלקות", "מראות", "נגעים", "מאי", "מלקות", "איכא", "בקוצץ", "בהרתו", "וכרבי", "אבין", "א\"ר", "אילעא", "דא\"ר", "אבין", "א\"ר", "אילעא", "כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה"]
def paragraph7 : List String := ["יציאות", "שבת", "מאי", "מלקות", "איכא", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "הוא", "וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "אין", "לוקין", "עליו", "משום", "הכי", "קא", "מוקמינא", "כר'", "ישמעאל", "דאמר", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "לוקין", "עליו"]

def words : List String := paragraph6 ++ paragraph7
abbrev flogged (negativeCommand capitalWarning yishmaelView : Bool) := negativeCommand && (!capitalWarning || yishmaelView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 12).take 2 = ["וכרבי", "אבין"]) else
  if p = «rabbi-ilai-(ii)» then decide ((words.drop 19).take 3 = ["אילעא", "כל", "מקום"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["ישמעאל", "ולמלקות"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 2 = ["בקוצץ", "בהרתו"]) ∧
    (flogged true false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 4 = ["לאו", "שניתן", "לאזהרת", "מיתת"]) ∧
    (flogged true true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FloggedForCuttingTheMark
