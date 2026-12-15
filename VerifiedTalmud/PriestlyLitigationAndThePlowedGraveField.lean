import VerifiedTalmud.Catalog
/-! 13a:8–9. Restrict to the reported litigation exception for rabbinic impurity. Other grounds are outside the model. Compare Torah-level impurity with the rabbinic field case for the same purpose. -/
namespace Talmud.PriestlyLitigationAndThePlowedGraveField
open Catalog

def paragraph8 : List String := ["ואם", "היה", "כהן", "מטמא", "בחוצה", "לארץ", "לדון", "ולערער", "עמהם", "וכשם", "שמטמא", "בחוצה", "לארץ", "כך", "מטמא", "בבית", "הקברות"]
def paragraph9 : List String := ["בבית", "הקברות", "סלקא", "דעתך", "טומאה", "דאורייתא", "היא", "אלא", "בית", "הפרס", "דרבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev litigationLeave (litigation rabbinic : Bool) := litigation && rabbinic

theorem textualCase (l : Bool) :
    ((words.drop 0).take 9 = ["ואם", "היה", "כהן", "מטמא", "בחוצה", "לארץ", "לדון", "ולערער", "עמהם"]) ∧
    (litigationLeave l true = l ∧ litigationLeave false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 21).take 7 = ["טומאה", "דאורייתא", "היא", "אלא", "בית", "הפרס", "דרבנן"]) ∧
    (litigationLeave l true ≠ litigationLeave l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PriestlyLitigationAndThePlowedGraveField
