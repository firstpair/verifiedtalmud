import VerifiedTalmud.Catalog
/-! 82a:7–8. The first flag says the first clause concerns a lav prohibition, the second that the last concerns a karet prohibition; Rabba’s answer needs both. Rabba himself taught that for nullification in Torah law a lav and karet are treated the same: any Torah prohibition gets the same rule, so his distinction contradicts his own rule (the Gemara leaves it a difficulty). -/
namespace Talmud.RabbaLavAndKaretContradiction
open Catalog

def paragraph7 : List String := ["רבה", "אמר", "רישא", "איסור", "לאו", "סיפא", "איסור", "כרת"]
def paragraph8 : List String := ["והא", "רבה", "הוא", "דאמר", "כל", "בדאורייתא", "לא", "שנא", "איסור", "לאו", "ולא", "שנא", "איסור", "כרת", "קשיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev clausesDiffer (lavFirst karetLast : Bool) : Bool := lavFirst && karetLast
abbrev torahSameRule (lav karet : Bool) : Bool := lav || karet

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["רבה", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 6 = ["רישא", "איסור", "לאו", "סיפא", "איסור", "כרת"]) ∧
    (clausesDiffer true true = true ∧ clausesDiffer l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 8 = ["לא", "שנא", "איסור", "לאו", "ולא", "שנא", "איסור", "כרת"]) ∧
    (torahSameRule true false = torahSameRule false true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.RabbaLavAndKaretContradiction
