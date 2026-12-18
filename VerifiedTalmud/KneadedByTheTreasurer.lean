import VerifiedTalmud.Catalog
/-! 67a:1. The flag says whether it was consecrated when kneaded. Exempt. -/
namespace Talmud.KneadedByTheTreasurer
open Catalog

def words : List String := ["גלגול", "הקדש", "פוטר", "דתנן", "הקדישה", "עיסתה", "עד", "שלא", "גלגלה", "ופדאתה", "חייבת", "משגלגלה", "ופדאתה", "חייבת", "הקדישה", "עד", "שלא", "גלגלה", "וגלגלה", "הגזבר", "ואחר", "כך", "פדאתה", "פטורה", "שבשעת", "חובתה", "היתה", "פטורה"]

abbrev obligated2967 (consecratedAtKneading : Bool) : Bool := !consecratedAtKneading

theorem textualCase  :
    ((words.drop 4).take 7 = ["הקדישה", "עיסתה", "עד", "שלא", "גלגלה", "ופדאתה", "חייבת"]) ∧
    (obligated2967 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["וגלגלה", "הגזבר", "ואחר", "כך", "פדאתה", "פטורה"]) ∧
    (obligated2967 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneadedByTheTreasurer
