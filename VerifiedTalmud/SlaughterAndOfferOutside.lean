import VerifiedTalmud.Catalog
/-! 106a:9. Count slaughter and offering. One. -/
namespace Talmud.SlaughterAndOfferOutside
open Catalog

def words : List String := ["מתני׳", "השוחט", "והמעלה", "בחוץ", "חייב", "על", "השחיטה", "וחייב", "על", "העלאה"]

abbrev liabilities2296 (slaughter offer : Bool) : Nat := (if slaughter then 1 else 0) + (if offer then 1 else 0)

theorem textualCase  :
    ((words.drop 1).take 9 = ["השוחט", "והמעלה", "בחוץ", "חייב", "על", "השחיטה", "וחייב", "על", "העלאה"]) ∧
    (liabilities2296 true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["חייב", "על", "השחיטה"]) ∧
    (liabilities2296 true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterAndOfferOutside
