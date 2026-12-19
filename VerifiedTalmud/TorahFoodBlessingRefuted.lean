import VerifiedTalmud.Catalog
/-! 21a:6. Food gives pleasure; Torah gives eternal life. Conclusive refutation. -/
namespace Talmud.TorahFoodBlessingRefuted
open Catalog

def words : List String := ["איכא", "למפרך", "מה", "למזון", "שכן", "נהנה", "ומה", "לתורה", "שכן", "חיי", "עולם", "ועוד", "תנן", "על", "המזון", "מברך", "לאחריו", "ואינו", "מברך", "לפניו", "תיובתא:"]

abbrev kalVaChomerValid4438 (distinctionExists : Bool) : Bool := !distinctionExists

theorem textualCase  :
    ((words.drop 2).take 9 = ["מה", "למזון", "שכן", "נהנה", "ומה", "לתורה", "שכן", "חיי", "עולם"]) ∧
    (kalVaChomerValid4438 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["מברך", "לאחריו", "ואינו", "מברך", "לפניו", "תיובתא:"]) ∧
    (kalVaChomerValid4438 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahFoodBlessingRefuted
