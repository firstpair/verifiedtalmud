import VerifiedTalmud.Catalog
/-! 76a:14–16. The first flag marks liability for her daughter’s daughter, which Scripture states; the second marks Rava’s verbal analogy. Abaye argues a fortiori from the granddaughter, which suffices without the analogy. The flags are as before. Rava derives the punishment by the verbal analogies henna–henna and zimma–zimma, which yields liability even without the a fortiori argument. -/
namespace Talmud.DaughterFromRapeBurnedByInference
open Catalog

def paragraph14 : List String := ["בתו", "מאנוסתו", "מנין", "האמר", "אביי", "ק\"ו", "על", "בת", "בתו", "ענוש", "על", "בתו", "לא", "כל", "שכן"]
def paragraph15 : List String := ["וכי", "עונשין", "מן", "הדין", "גלויי", "מילתא", "בעלמא", "הוא"]
def paragraph16 : List String := ["רבא", "אמר", "אמר", "לי", "ר'", "יצחק", "בר", "אבדימי", "אתיא", "הנה", "הנה", "אתיא", "זמה", "זמה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev liableForDaughter (granddaughterLiable verbalAnalogy : Bool) : Bool := granddaughterLiable || verbalAnalogy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 2 = ["האמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 23).take 4 = ["רבא", "אמר", "אמר", "לי"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 28).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 6).take 9 = ["על", "בת", "בתו", "ענוש", "על", "בתו", "לא", "כל", "שכן"]) ∧
    (liableForDaughter true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 31).take 6 = ["אתיא", "הנה", "הנה", "אתיא", "זמה", "זמה"]) ∧
    (liableForDaughter g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DaughterFromRapeBurnedByInference
