import VerifiedTalmud.Catalog
/-! 18b:12. In the alternative report, the mishna concerns removal of a handful and the baraita concerns offerings without that removal. Restrict the model to the pourer. Hold all other requirements fixed and compare the two classes of offering. -/
namespace Talmud.NahmansTwoClassesOfMealOfferings
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "בנקמצות", "כאן", "בשאין", "נקמצות"]

abbrev speaker := «rav-nachman-b-yaakov»
abbrev passes (handful priest : Bool) := handful || priest

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["איכא", "דאמרי", "אמר", "רב", "נחמן", "לא", "קשיא"] ∧
     (words.drop 7).take 5 = ["כאן", "בנקמצות", "כאן", "בשאין", "נקמצות"]) ∧
    (speaker = «rav-nachman-b-yaakov» ∧ passes true false = true ∧ passes false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 5 = ["כאן", "בנקמצות", "כאן", "בשאין", "נקמצות"]) ∧
    (passes true p = passes false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NahmansTwoClassesOfMealOfferings
