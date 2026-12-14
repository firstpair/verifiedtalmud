import VerifiedTalmud.Catalog
/-! 89a:7–8. The first flag marks an honest measure, the second an honest weight. Using diverse measures leaves the house empty. Only a perfect and just weight and a perfect and just measure together bring wealth. -/
namespace Talmud.DiverseMeasuresInTheHouse
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "מסורא", "(דברים", "כה,", "יד)", "לא", "יהיה", "לך", "בביתך", "מה", "טעם", "משום", "איפה", "ואיפה"]
def paragraph8 : List String := ["לא", "יהיה", "לך", "בכיסך", "מה", "טעם", "משום", "אבן", "ואבן", "אבל", "אבן", "שלמה", "וצדק", "יהיה", "לך", "איפה", "שלמה", "וצדק", "יהיה", "לך"]

def words : List String := paragraph7 ++ paragraph8
abbrev prospers (honestMeasure honestWeight : Bool) := honestMeasure && honestWeight

def inPassage (p : Person) : Bool :=
  if p = «rav-yehuda-of-sura» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "מסורא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehuda-of-sura» = true ∧
     (words.drop 7).take 9 = ["לא", "יהיה", "לך", "בביתך", "מה", "טעם", "משום", "איפה", "ואיפה"]) ∧
    (prospers false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehuda-of-sura» = true ∧
     (words.drop 25).take 6 = ["אבל", "אבן", "שלמה", "וצדק", "יהיה", "לך"]) ∧
    (prospers true true = true ∧ prospers m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DiverseMeasuresInTheHouse
