import VerifiedTalmud.Catalog
/-! 22b:13. In the objection, the only available basis for proclamation is a distinguishing mark. The secluded site protects it. Hold a mark present in both places and assume only the public one is vulnerable. This is the objection’s inference. -/
namespace Talmud.TramplingAndTheBundleObjection
open Catalog

def words : List String := ["תנן", "כריכות", "ברה\"ר", "הרי", "אלו", "שלו", "ברה\"י", "נוטל", "ומכריז", "ה\"ד", "אי", "דלית", "בהו", "סימן", "ברה\"י", "מאי", "מכריז", "אלא", "לאו", "דאית", "בהו", "סימן", "וקתני", "ברה\"ר", "הרי", "אלו", "שלו", "אלמא", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "תיובתא", "דרבא"]

abbrev announce (accept vulnerable marked : Bool) := marked && (!vulnerable || accept)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 35).take 1 = ["דרבא"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 8 = ["כריכות", "ברה\"ר", "הרי", "אלו", "שלו", "ברה\"י", "נוטל", "ומכריז"] ∧
     (words.drop 10).take 7 = ["אי", "דלית", "בהו", "סימן", "ברה\"י", "מאי", "מכריז"]) ∧
    (announce a false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["אלא", "לאו", "דאית", "בהו", "סימן"] ∧
     (words.drop 27).take 9 = ["אלמא", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "תיובתא", "דרבא"]) ∧
    ((announce a true true = false ∧ announce a false true = true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TramplingAndTheBundleObjection
