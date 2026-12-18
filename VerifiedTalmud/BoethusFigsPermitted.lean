import VerifiedTalmud.Catalog
/-! 65b:6. The flag says whether the flavor detracts. Permitted. -/
namespace Talmud.BoethusFigsPermitted
open Catalog

def words : List String := ["גמ׳", "מעשה", "לסתור", "חסורי", "מיחסרא", "והכי", "קתני", "אם", "נותן", "טעם", "לפגם", "הוא", "מותר", "ומעשה", "נמי", "בביתוס", "בן", "זונן", "שהיה", "מביא", "גרוגרות", "בספינה", "ונשתברה", "חבית", "של", "יין", "נסך", "ונפל", "על", "גביהן", "ובא", "מעשה", "לפני", "חכמים", "והתירום"]

abbrev permitted3393 (detriment : Bool) : Bool := detriment

theorem textualCase  :
    ((words.drop 7).take 6 = ["אם", "נותן", "טעם", "לפגם", "הוא", "מותר"]) ∧
    (permitted3393 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 5 = ["ובא", "מעשה", "לפני", "חכמים", "והתירום"]) ∧
    (permitted3393 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoethusFigsPermitted
