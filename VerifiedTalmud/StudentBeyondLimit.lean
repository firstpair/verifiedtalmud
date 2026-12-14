import VerifiedTalmud.Catalog
/-! 43b:16. A true flag means he went beyond the Sabbath limit. The student, Neḥemya son of Rav Ḥanilai, has no catalog entry and is not a Lean term. The model ties the report only to his location. -/
namespace Talmud.StudentBeyondLimit
open Catalog

def words : List String := ["נחמיה", "בריה", "דרב", "חנילאי", "משכתיה", "שמעתא", "ונפק", "חוץ", "לתחום", "אמר", "ליה", "רב", "חסדא", "לרב", "נחמן", "נחמיה", "תלמידך", "שרוי", "בצער"]

abbrev distressed (outside : Bool) := outside

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["רב", "חסדא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 3 = ["ונפק", "חוץ", "לתחום"]) ∧
    (distressed o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 4 = ["נחמיה", "תלמידך", "שרוי", "בצער"]) ∧
    (distressed false = false ∧ distressed o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StudentBeyondLimit
