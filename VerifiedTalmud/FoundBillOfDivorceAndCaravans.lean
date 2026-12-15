import VerifiedTalmud.Catalog
/-! 18a:11–12. The first flag says caravans pass there often, the second that two men of the same name are known in the town. Rabba (Rabbah bar Naḥmani): where caravans are rare the document is returned. Even where caravans are common the concern applies only when two men of the same name are known in one town; “Yosef ben Shimon” is a placeholder name, not a person. -/
namespace Talmud.FoundBillOfDivorceAndCaravans
open Catalog

def paragraph11 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]
def paragraph12 : List String := ["ואפי'", "במקום", "שהשיירות", "מצויות", "והוא", "שהוחזקו", "שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]

def words : List String := paragraph11 ++ paragraph12
abbrev returnDocument (caravansCommon twoSameNames : Bool) : Bool := !(caravansCommon && twoSameNames)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "לא", "קשיא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 9 = ["כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]) ∧
    (returnDocument false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 8 = ["והוא", "שהוחזקו", "שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]) ∧
    (returnDocument true false = true ∧ returnDocument true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundBillOfDivorceAndCaravans
