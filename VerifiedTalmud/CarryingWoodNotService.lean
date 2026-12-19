import VerifiedTalmud.Catalog
/-! 104a:11. The flag says whether it is wood. Not a service. -/
namespace Talmud.CarryingWoodNotService
open Catalog

def words : List String := ["ולא", "והא", "כתיב", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "והקטיר", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש", "אלא", "אימא", "בהולכת", "עצים", "למערכה", "דלאו", "עבודה", "היא"]

abbrev service3600 (wood : Bool) : Bool := !wood

theorem textualCase  :
    ((words.drop 14).take 4 = ["זו", "הולכת", "אברים", "לכבש"]) ∧
    (service3600 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["אלא", "אימא", "בהולכת", "עצים", "למערכה", "דלאו", "עבודה", "היא"]) ∧
    (service3600 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingWoodNotService
