import VerifiedTalmud.Catalog
/-! 103a:16. Model the local choice between cutting and uprooting, together with a positive duty to plow where customary. The continuation allows either party to resist a unilateral switch. For whole lots measured in the same units, take a fixed number of parts in each lot. The allotments add without changing that share, as in the grain and straw comparison and the continuation about vine branches and poles. -/
namespace Talmud.FieldCustomAndDividedProduce
open Catalog

def words : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "מקום", "שנהגו", "לקצור", "יקצור", "לעקור", "יעקור", "לחרוש", "אחריו", "יחרוש", "הכל", "כמנהג", "המדינה", "כשם", "שחולקין", "בתבואה", "כך", "חולקין", "בתבן", "ובקש", "כשם", "שחולקין", "ביין", "כך", "חולקין"]
def context103bp1 : List String := ["בזמורות", "ובקנים", "ושניהם", "מספקין", "את", "הקנים:"]
def context103bp2 : List String := ["גמ׳", "תנא", "מקום", "שנהגו", "לקצור", "אינו", "רשאי", "לעקור", "לעקור", "אינו", "רשאי", "לקצור", "ושניהם", "מעכבין", "זה", "על", "זה"]


def conforms (customCut actualCut customPlow actualPlow : Bool) :=
  (customCut == actualCut) && (!customPlow || actualPlow)
def allot (parts unitYield : Nat) := parts * unitYield

theorem method (cut plow actual : Bool) :
    ((context103bp2.drop 12).take 5 = ["ושניהם", "מעכבין", "זה", "על", "זה"] ∧
     (words.drop 4).take 12 = ["מקום", "שנהגו", "לקצור", "יקצור", "לעקור", "יעקור", "לחרוש", "אחריו", "יחרוש", "הכל", "כמנהג", "המדינה"]) ∧
    (conforms cut (!cut) plow actual = false ∧ (conforms cut cut plow actual = true ↔ plow = false ∨ actual = true)) := by
  refine ⟨by decide, ?_⟩
  cases cut <;> cases plow <;> cases actual <;> decide

theorem byproducts (parts crop residue : Nat) :
    ((context103bp1.drop 0).take 6 = ["בזמורות", "ובקנים", "ושניהם", "מספקין", "את", "הקנים:"] ∧
     (words.drop 16).take 12 = ["כשם", "שחולקין", "בתבואה", "כך", "חולקין", "בתבן", "ובקש", "כשם", "שחולקין", "ביין", "כך", "חולקין"]) ∧
    (allot parts (crop + residue) = allot parts crop + allot parts residue) := by
  refine ⟨by decide, ?_⟩
  exact Nat.mul_add parts crop residue

end Talmud.FieldCustomAndDividedProduce
