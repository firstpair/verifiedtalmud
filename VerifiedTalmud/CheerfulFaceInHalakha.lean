import VerifiedTalmud.Catalog
/-! 63b:7. The flags mark the Holy One showing Moses a cheerful face and Moses showing one to Israel. “You and I will show a cheerful face in halakha”: both. As I showed you a cheerful face, so you show Israel one: the first is given, the second is required of Moses. -/
namespace Talmud.CheerfulFaceInHalakha
open Catalog

def words : List String := ["(שמות", "לג,", "יא)", "ודבר", "ה'", "אל", "משה", "פנים", "אל", "פנים", "אמר", "ר'", "יצחק", "אמר", "לו", "הקדוש", "ברוך", "הוא", "למשה", "משה", "אני", "ואתה", "נסביר", "פנים", "בהלכה", "איכא", "דאמרי", "כך", "אמר", "לו", "הקדוש", "ברוך", "הוא", "למשה", "כשם", "שאני", "הסברתי", "לך", "פנים", "כך", "אתה", "הסבר", "פנים", "לישראל", "והחזר", "האהל", "למקומו"]

abbrev facesShown (godToMoses mosesToIsrael : Bool) : Nat := (if godToMoses then 1 else 0) + (if mosesToIsrael then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 3 = ["אמר", "ר'", "יצחק"]) else
  if p = «moses» then decide ((words.drop 17).take 3 = ["הוא", "למשה", "משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 20).take 5 = ["אני", "ואתה", "נסביר", "פנים", "בהלכה"]) ∧
    (facesShown true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 39).take 5 = ["כך", "אתה", "הסבר", "פנים", "לישראל"]) ∧
    (facesShown true false = 1 ∧ facesShown true false + 1 = facesShown true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CheerfulFaceInHalakha
