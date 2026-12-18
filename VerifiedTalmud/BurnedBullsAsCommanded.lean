import VerifiedTalmud.Catalog
/-! 104a:20. The flag says whether they are burned as commanded. They do not. -/
namespace Talmud.BurnedBullsAsCommanded
open Catalog

def words : List String := ["מתני׳", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "בזמן", "שהן", "נשרפין", "כמצותן", "נשרפים", "בבית", "הדשן", "ומטמאין", "בגדים", "ואם", "אינן", "נשרפין", "כמצותן", "נשרפין", "בבית", "הבירה", "ואינן", "מטמאין", "בגדים"]

abbrev defilesGarments2340 (asCommanded : Bool) := asCommanded

theorem textualCase  :
    ((words.drop 5).take 9 = ["בזמן", "שהן", "נשרפין", "כמצותן", "נשרפים", "בבית", "הדשן", "ומטמאין", "בגדים"]) ∧
    (defilesGarments2340 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 10 = ["ואם", "אינן", "נשרפין", "כמצותן", "נשרפין", "בבית", "הבירה", "ואינן", "מטמאין", "בגדים"]) ∧
    (defilesGarments2340 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedBullsAsCommanded
