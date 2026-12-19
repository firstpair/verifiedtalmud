import VerifiedTalmud.Catalog
/-! 85b:12. Not initially, valid if brought. Invalid even if brought. -/
namespace Talmud.OliveOilSourcesForMeal
open Catalog

def words : List String := ["אין", "מביאין", "לא", "מבית", "הזבלים", "ולא", "מבית", "השלחים", "ולא", "מן", "מה", "שנזרע", "ביניהם", "ואם", "הביא", "כשר", "אין", "מביאין", "אנפקטן", "ואם", "הביא", "כשר", "אין", "מביאין", "מן", "הגרגרין", "שנשרו", "במים", "ולא", "מן", "הכבשים", "ולא", "מן", "השלוקים", "ואם", "הביא", "פסול:"]

abbrev validIfBrought4453 (soakedPickledBoiled : Bool) : Bool := !soakedPickledBoiled

theorem textualCase  :
    ((words.drop 13).take 3 = ["ואם", "הביא", "כשר"]) ∧
    (validIfBrought4453 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 3 = ["ואם", "הביא", "פסול:"]) ∧
    (validIfBrought4453 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveOilSourcesForMeal
