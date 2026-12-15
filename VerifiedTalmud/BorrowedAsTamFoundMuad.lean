import VerifiedTalmud.Catalog
/-! 40a:22–23. The number is the full damage, here 100; the owner pays half and the borrower half. The flag says the borrower knew the ox was a gorer; Rav sets the baraita in that case, so the borrower pays his half. -/
namespace Talmud.BorrowedAsTamFoundMuad
open Catalog

def paragraph22 : List String := ["אמר", "מר", "שאלו", "בחזקת", "תם", "ונמצא", "מועד", "בעלים", "משלמין", "חצי", "נזק", "ושואל", "חצי", "נזק", "ואמאי", "לימא", "ליה", "תורא", "שאילי", "אריא", "לא", "שאילי"]
def paragraph23 : List String := ["אמר", "רב", "הכא", "במאי", "עסקינן", "שהכיר", "בו", "שהוא", "נגחן"]

def words : List String := paragraph22 ++ paragraph23
abbrev ownerShare (damage : Nat) : Nat := damage / 2
abbrev borrowerShare (damage : Nat) : Nat := damage / 2
abbrev borrowerLiable (p : Person) (knewItGored : Bool) : Bool := decide (p = «rav») && knewItGored

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 23).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["בעלים", "משלמין", "חצי", "נזק", "ושואל", "חצי", "נזק"]) ∧
    (ownerShare 100 = 50 ∧ borrowerShare 100 = 50 ∧ ownerShare 100 + borrowerShare 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 7 = ["הכא", "במאי", "עסקינן", "שהכיר", "בו", "שהוא", "נגחן"]) ∧
    (borrowerLiable «rav» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BorrowedAsTamFoundMuad
