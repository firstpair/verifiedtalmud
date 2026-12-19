import VerifiedTalmud.Catalog
/-! 92a:8–9. The flag says whether the large one. Asked. -/
namespace Talmud.BigRoofSmallRoof
open Catalog

def paragraph8 : List String := ["מתני׳", "גג", "גדול", "סמוך", "לקטן", "הגדול", "מותר", "והקטן", "אסור", "חצר", "גדולה", "שנפרצה", "לקטנה", "גדולה", "מותרת", "וקטנה", "אסורה", "מפני", "שהיא", "כפתחה", "של", "גדולה:"]
def paragraph9 : List String := ["גמ׳", "למה", "לי'", "למיתני", "תרתי"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted4888 (large : Bool) : Bool := large

theorem textualCase  :
    ((words.drop 1).take 8 = ["גג", "גדול", "סמוך", "לקטן", "הגדול", "מותר", "והקטן", "אסור"]) ∧
    (permitted4888 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["למה", "לי'", "למיתני", "תרתי"]) ∧
    (permitted4888 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BigRoofSmallRoof
