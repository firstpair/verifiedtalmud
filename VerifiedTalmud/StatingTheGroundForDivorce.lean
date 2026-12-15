import VerifiedTalmud.Catalog
/-! 45b:16. Isolate the reported restriction on remarriage in the reputation case. The statement to her is a separate requirement. Hold all conditions apart from the explicit statement fixed. This comparison does not treat the words alone as sufficient. -/
namespace Talmud.StatingTheGroundForDivorce
open Catalog

def words : List String := ["גמ׳", "א\"ר", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "והוא", "שאמר", "לה", "משום", "שם", "רע", "אני", "מוציאך"]

abbrev applies (otherConditions saidGround : Bool) := otherConditions && saidGround

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 1).take 4 = ["א\"ר", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 8 = ["והוא", "שאמר", "לה", "משום", "שם", "רע", "אני", "מוציאך"]) ∧
    (applies o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 5 = ["משום", "שם", "רע", "אני", "מוציאך"]) ∧
    (applies o true ≠ applies o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StatingTheGroundForDivorce
