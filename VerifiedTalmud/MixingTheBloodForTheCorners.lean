import VerifiedTalmud.Catalog
/-! 57b:12–13. The first flag marks Rabbi Yoshiya’s rule that two items in one verse are joined; the second marks an explicit “together”. Without the word, the blood is mixed only under Rabbi Yoshiya’s rule. -/
namespace Talmud.MixingTheBloodForTheCorners
open Catalog

def paragraph12 : List String := ["עירה", "דם", "הפר", "לתוך", "דם", "השעיר", "תנן", "כמאן", "דאמר", "מערבין", "לקרנות", "דאיתמר", "רבי", "יאשיה", "ורבי", "יונתן", "חד", "אמר", "מערבין", "וחד", "אמר", "אין", "מערבין"]
def paragraph13 : List String := ["תסתיים", "דר'", "יאשיה", "הוא", "דאמר", "מערבין", "דאמר", "אע\"ג", "דלא", "כתיב", "יחדיו", "כמאן", "דכתיב", "יחדיו", "דמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev mixed (yoshiyaRule writtenTogether : Bool) := yoshiyaRule || writtenTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 12).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 14).take 2 = ["ורבי", "יונתן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 16).take 7 = ["חד", "אמר", "מערבין", "וחד", "אמר", "אין", "מערבין"]) ∧
    (mixed y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 31).take 7 = ["דלא", "כתיב", "יחדיו", "כמאן", "דכתיב", "יחדיו", "דמי"]) ∧
    (mixed y false = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MixingTheBloodForTheCorners
