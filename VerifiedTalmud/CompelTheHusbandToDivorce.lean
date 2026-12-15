import VerifiedTalmud.Catalog
/-! 109a:4. The husband, to give a divorce. The first flag says the girl is a minor, the second that the one compelled is the husband; an adult is not covered. Pressure on the father would fit the adult better than the minor, the reverse of the baraita. The first flag says she is a minor, the second that she is an adult. -/
namespace Talmud.CompelTheHusbandToDivorce
open Catalog

def words : List String := ["תנא", "במה", "דברים", "אמורים", "בגדולה", "אבל", "בקטנה", "כופין", "כופין", "למאן", "אילימא", "לאב", "איפכא", "מיבעי", "ליה", "אלא", "אמר", "רבא", "כופין", "לבעל", "ליתן", "גט"]

abbrev compelled (minor isHusband : Bool) : Bool := minor && isHusband
abbrev fatherReading (minor : Bool) (adult : Bool) : Bool := adult && !minor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["כופין", "לבעל", "ליתן", "גט"]) ∧
    (compelled true true = true ∧ compelled false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["אילימא", "לאב", "איפכא", "מיבעי", "ליה"]) ∧
    (fatherReading false true = true ∧ fatherReading true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CompelTheHusbandToDivorce
