import VerifiedTalmud.Catalog
/-! 66a:14–16. The first flag marks a union forbidden to the priest, the second slaves of usufruct property. It is a decree lest she feed them teruma after his death; iron-sheep slaves still eat. The first flag marks a priest’s daughter, the second a widow. A widowed priestess would reason that she ate teruma before and may return to it. -/
namespace Talmud.WidowedPriestessAndUsufructSlaves
open Catalog

def paragraph14 : List String := ["רב", "אשי", "אמר", "גזירה", "שמא", "תאכיל", "לאחר", "מיתה"]
def paragraph15 : List String := ["אלא", "מעתה", "בת", "ישראל", "שנשאת", "לכהן", "לא", "תאכיל", "גזירה", "שמא", "תאכיל", "לאחר", "מיתה"]
def paragraph16 : List String := ["אלא", "אמר", "רב", "אשי", "באלמנה", "כהנת", "דאתיא", "לאורויי", "מעיקרא", "אכלי", "בתרומה", "דבי", "נשא", "אינסבי", "ליה", "להאי", "אכלי", "בתרומה", "דגבראי", "והשתא", "הדרי", "לי", "למילתיה", "קמייתא", "ולא", "ידעה", "דמעיקרא", "לא", "שויתה", "לנפשה", "חללה", "השתא", "שויתה", "לנפשה", "חללה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev slavesEat (forbiddenUnion usufruct : Bool) : Bool := !(forbiddenUnion && usufruct)
abbrev misled (priestess widow : Bool) : Bool := priestess && widow

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["רב", "אשי", "אמר", "גזירה", "שמא", "תאכיל", "לאחר", "מיתה"]) ∧
    (slavesEat true true = false ∧ slavesEat u false = true ∧ slavesEat false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 4 = ["באלמנה", "כהנת", "דאתיא", "לאורויי"]) ∧
    (misled true true = true ∧ misled false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WidowedPriestessAndUsufructSlaves
