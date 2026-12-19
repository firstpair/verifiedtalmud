import VerifiedTalmud.Catalog
/-! 60a:1. Cannot. All the more. -/
namespace Talmud.CannotLookAtSun
open Catalog

def words : List String := ["חזינא", "ליה", "אזל", "אוקמיה", "להדי", "יומא", "בתקופת", "תמוז", "א\"ל", "איסתכל", "ביה", "א\"ל", "לא", "מצינא", "א\"ל", "יומא", "דחד", "משמשי", "דקיימי", "קמי", "דקודשא", "בריך", "הוא", "אמרת", "לא", "מצינא", "לאיסתכלא", "ביה", "שכינה", "לא", "כל", "שכן"]

abbrev see5351 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 3 = ["א\"ל", "לא", "מצינא"]) ∧
    (see5351 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["שכינה", "לא", "כל", "שכן"]) ∧
    (see5351 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CannotLookAtSun
