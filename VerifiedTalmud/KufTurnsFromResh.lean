import VerifiedTalmud.Catalog
/-! 104a:7. Holy and wicked. A crown. -/
namespace Talmud.KufTurnsFromResh
open Catalog

def words : List String := ["קו\"ף", "קדוש", "רי\"ש", "רשע", "מאי", "טעמא", "מהדר", "אפיה", "דקו\"ף", "מרי\"ש", "אמר", "הקב\"ה", "אין", "אני", "יכול", "להסתכל", "ברשע", "ומאי", "טעמא", "מהדרה", "תגיה", "דקו\"ף", "לגבי", "רי\"ש", "אמר", "הקב\"ה", "אם", "חוזר", "בו", "אני", "קושר", "לו", "כתר", "כמותי", "ומ\"ט", "כרעיה", "דקו\"ף", "תלויה", "דאי", "הדר", "ביה", "ליעייל"]

abbrev crown4002 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["קו\"ף", "קדוש", "רי\"ש", "רשע"]) ∧
    (crown4002 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 8 = ["אם", "חוזר", "בו", "אני", "קושר", "לו", "כתר", "כמותי"]) ∧
    (crown4002 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KufTurnsFromResh
