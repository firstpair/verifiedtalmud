import VerifiedTalmud.Catalog
/-! 60b:5–6. Asked. Altar aspect. -/
namespace Talmud.CommonFeatureAltarSide
open Catalog

def paragraph5 : List String := ["וניהדר", "דינא", "וניתי", "במה", "הצד"]
def paragraph6 : List String := ["משום", "דאיכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "מזבח"]

def words : List String := paragraph5 ++ paragraph6
abbrev refuted5526 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["וניהדר", "דינא", "וניתי", "במה", "הצד"]) ∧
    (refuted5526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["שכן", "יש", "בהן", "צד", "מזבח"]) ∧
    (refuted5526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommonFeatureAltarSide
