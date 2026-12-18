import VerifiedTalmud.Catalog
/-! 47b:1. The flag says whether the homeowner gave permission. The homeowner is liable. -/
namespace Talmud.EnteredWithPermission
open Catalog

def words : List String := ["ברשות", "ונגחו", "שורו", "של", "בעל", "הבית", "או", "שנשכו", "כלבו", "של", "בעל", "הבית", "פטור", "נגח", "הוא", "שורו", "של", "בעל", "הבית", "חייב", "נפל", "לבורו", "והבאיש", "מימיו", "חייב", "היה", "אביו", "או", "בנו", "לתוכו", "משלם", "את", "הכופר", "ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]

abbrev homeownerLiable3237 (permission : Bool) : Bool := permission

theorem textualCase  :
    ((words.drop 0).take 6 = ["ברשות", "ונגחו", "שורו", "של", "בעל", "הבית"]) ∧
    (homeownerLiable3237 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]) ∧
    (homeownerLiable3237 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnteredWithPermission
