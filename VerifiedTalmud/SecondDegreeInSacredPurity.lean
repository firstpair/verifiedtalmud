import VerifiedTalmud.Catalog
/-! 35b:4–5. Non-sacred food kept at the purity of sacred food has a third degree there. On that view such food is like ordinary non-sacred food, which stops at the second degree. -/
namespace Talmud.SecondDegreeInSacredPurity
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "הונא", "בר", "נתן", "השני", "שבחולין", "מטמא", "משקה", "חולין", "ופוסל", "אוכלי", "תרומה", "והשלישי", "מטמא", "משקה", "קדש", "ופוסל", "אוכלי", "קדש", "בחולין", "שנעשו", "על", "טהרת", "הקדש"]
def paragraph5 : List String := ["תנאי", "היא", "דתניא", "חולין", "שנעשו", "על", "טהרת", "קדש", "הרי", "הן", "כחולין"]

def words : List String := paragraph4 ++ paragraph5
def lastDegree (treatedAsSacred : Bool) : Nat := if treatedAsSacred then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 13).take 12 = ["והשלישי", "מטמא", "משקה", "קדש", "ופוסל", "אוכלי", "קדש", "בחולין", "שנעשו", "על", "טהרת", "הקדש"]) ∧
    (lastDegree true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 28).take 8 = ["חולין", "שנעשו", "על", "טהרת", "קדש", "הרי", "הן", "כחולין"]) ∧
    (lastDegree false = 2 ∧ lastDegree false < lastDegree true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondDegreeInSacredPurity
