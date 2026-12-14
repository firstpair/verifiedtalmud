import VerifiedTalmud.Catalog
/-! 44b:10–11. The first flag marks a sale with guarantee, the second an item found not to belong to the seller. Without a guarantee the buyer has no claim. The first flag marks a seller who keeps the field available for his own creditor by upholding the sale. Ravin bar Shmuel, who reports this, has no catalog entry. -/
namespace Talmud.SellerWithoutGuaranteeAsWitness
open Catalog

def paragraph10 : List String := ["ורב", "זביד", "אמר", "אפילו", "נמצאת", "שאינה", "שלו", "אינו", "חוזר", "עליו", "דא\"ל", "להכי", "זביני", "לך", "שלא", "באחריות"]
def paragraph11 : List String := ["גופא", "אמר", "רבין", "בר", "שמואל", "משמיה", "דשמואל", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "אין", "מעיד", "לו", "עליה", "מפני", "שמעמידה", "בפני", "בעל", "חובו", "היכי", "דמי"]

def words : List String := paragraph10 ++ paragraph11
abbrev buyerRecovers (withGuarantee notSellers : Bool) : Bool := withGuarantee && notSellers
abbrev mayTestify (keepsFieldForCreditor withGuarantee : Bool) : Bool := !keepsFieldForCreditor && !withGuarantee

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 3 = ["ורב", "זביד", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 2 = ["משמיה", "דשמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 7 = ["אפילו", "נמצאת", "שאינה", "שלו", "אינו", "חוזר", "עליו"]) ∧
    (buyerRecovers false n = false ∧ buyerRecovers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 9 = ["אין", "מעיד", "לו", "עליה", "מפני", "שמעמידה", "בפני", "בעל", "חובו"]) ∧
    (mayTestify true false = false ∧ mayTestify false g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SellerWithoutGuaranteeAsWitness
