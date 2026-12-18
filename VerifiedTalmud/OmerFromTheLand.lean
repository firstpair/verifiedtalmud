import VerifiedTalmud.Catalog
/-! 84a:1. The flag says whether the grain is from the land. No. -/
namespace Talmud.OmerFromTheLand
open Catalog

def words : List String := ["אבל", "בארץ", "לא", "פליגי", "דעומר", "ושתי", "הלחם", "מארץ", "אין", "מחוצה", "לארץ", "לא"]

abbrev valid3208 (fromLand : Bool) : Bool := fromLand

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "בארץ", "לא", "פליגי"]) ∧
    (valid3208 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["דעומר", "ושתי", "הלחם", "מארץ", "אין", "מחוצה", "לארץ", "לא"]) ∧
    (valid3208 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerFromTheLand
