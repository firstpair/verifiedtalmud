import VerifiedTalmud.Catalog
/-! 40a:5–6. All the more. Forbade them. -/
namespace Talmud.BroughtForGentiles
open Catalog

def paragraph5 : List String := ["מאי", "אמרת", "מחוץ", "לתחום", "אתיא", "הבא", "בשביל", "ישראל", "זה", "מותר", "לאכול", "לישראל", "אחר", "וכל", "שכן", "האי", "דאדעתא", "דנכרים", "אתא"]
def paragraph6 : List String := ["כיון", "דחזא", "דקא", "מפשי", "ומייתי", "להו", "אסר", "להו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted4051 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 6 = ["וכל", "שכן", "האי", "דאדעתא", "דנכרים", "אתא"]) ∧
    (permitted4051 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["כיון", "דחזא", "דקא", "מפשי", "ומייתי", "להו", "אסר", "להו:"]) ∧
    (permitted4051 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BroughtForGentiles
