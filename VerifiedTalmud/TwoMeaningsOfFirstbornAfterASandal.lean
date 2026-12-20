import VerifiedTalmud.Catalog
/-! 25b:21. In the proposed ordering of the twins give inheritance and redemption separate tests. The preceding sandal opens the womb but is not a preceding heir. Hold fixed all conditions about the surviving son and his parents. Use the later challenge about emerging together to isolate the timing assumption. With no earlier heir, changing the opening affects only the second coordinate. This does not settle the order of birth. -/
namespace Talmud.TwoMeaningsOfFirstbornAfterASandal
open Catalog

def words : List String := ["סנדל", "דתנן"]
def context26ap1 : List String := ["גבי", "בכורות", "למאי", "הלכתא"]
def context26ap2 : List String := ["לבא", "אחריו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]
def context26ap7 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "ומי", "איתנהו", "להני", "שינויי", "והא", "תניא", "כשהן", "יוצאין", "אין", "יוצאין", "אלא", "כרוכין"]


def firstborn (earlierHeir earlierOpening : Bool) := (!earlierHeir,!earlierOpening)

theorem distinct (h o : Bool) :
    ((context26ap1.drop 0).take 4 = ["גבי", "בכורות", "למאי", "הלכתא"] ∧
     (context26ap2.drop 0).take 7 = ["לבא", "אחריו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"] ∧
     (words.drop 0).take 2 = ["סנדל", "דתנן"]) ∧
    (firstborn h o = (true,false) ↔ h = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem ordering (o : Bool) :
    ((context26ap1.drop 0).take 4 = ["גבי", "בכורות", "למאי", "הלכתא"] ∧
     (context26ap2.drop 0).take 7 = ["לבא", "אחריו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"] ∧
     (context26ap7.drop 13).take 4 = ["אין", "יוצאין", "אלא", "כרוכין"] ∧
     (words.drop 0).take 2 = ["סנדל", "דתנן"]) ∧
    ((firstborn false o).1 = (firstborn false (!o)).1 ∧ (firstborn false o).2 ≠ (firstborn false (!o)).2) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoMeaningsOfFirstbornAfterASandal
