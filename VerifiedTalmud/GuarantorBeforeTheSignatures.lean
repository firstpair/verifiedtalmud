import VerifiedTalmud.Catalog
/-! 176a:6–8. A guarantee written after the signatures never reaches liened property, whatever its wording. The second flag marks the wording “and so-and-so is a guarantor,” which joins the guarantee to the loan. -/
namespace Talmud.GuarantorBeforeTheSignatures
open Catalog

def paragraph6 : List String := ["ערב", "היוצא", "לאחר", "חיתום", "שטרות", "וכו':", "אמר", "רב", "קודם", "חיתום", "שטרות", "גובה", "מנכסים", "משועבדים", "לאחר", "חיתום", "שטרות", "גובה", "מנכסים", "בני", "חורין"]
def paragraph7 : List String := ["זמנין", "אמר", "רב", "אפילו", "קודם", "חיתום", "שטרות", "אינו", "גובה", "אלא", "מנכסים", "בני", "חורין"]
def paragraph8 : List String := ["קשיא", "דרב", "אדרב", "לא", "קשיא", "הא", "דכתב", "ביה", "פלוני", "ערב", "הא", "דכתב", "ביה", "ופלוני", "ערב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev fromLienedProperty (beforeSigning joinedByAnd : Bool) := beforeSigning && joinedByAnd

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "קודם"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["לאחר", "חיתום", "שטרות", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (fromLienedProperty false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 39).take 10 = ["הא", "דכתב", "ביה", "פלוני", "ערב", "הא", "דכתב", "ביה", "ופלוני", "ערב"]) ∧
    (fromLienedProperty b v = true ↔ (b = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

end Talmud.GuarantorBeforeTheSignatures
