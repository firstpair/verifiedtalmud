import VerifiedTalmud.Catalog
/-! 48a:4–5. The flags record whether the material was used for insulating and whether the owner renounced its other uses. It is set aside only if both hold. The same definition. One who lacks straw does not renounce a basket of soft material by insulating in it, so the material is not set aside. -/
namespace Talmud.SoftMaterialNotRenounced
open Catalog

def paragraph4 : List String := ["ולא", "בתבן:", "בעא", "מיניה", "רב", "אדא", "בר", "מתנה", "מאביי", "מוכין", "שטמן", "בהן", "מהו", "לטלטלן", "בשבת"]
def paragraph5 : List String := ["א\"ל", "וכי", "מפני", "שאין", "לו", "קופה", "של", "תבן", "עומד", "ומפקיר", "קופה", "של", "מוכין"]

def words : List String := paragraph4 ++ paragraph5
abbrev muktze (usedToInsulate ownerRenounces : Bool) := usedToInsulate && ownerRenounces

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 4).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «abaye» then decide ((words.drop 8).take 1 = ["מאביי"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["מוכין", "שטמן", "בהן", "מהו", "לטלטלן", "בשבת"]) ∧
    (muktze u r = true ↔ u = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 12 = ["וכי", "מפני", "שאין", "לו", "קופה", "של", "תבן", "עומד", "ומפקיר", "קופה", "של", "מוכין"]) ∧
    (muktze u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SoftMaterialNotRenounced
