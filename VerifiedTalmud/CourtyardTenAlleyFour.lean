import VerifiedTalmud.Catalog
/-! 5b:6. The flag says whether a courtyard. Four. -/
namespace Talmud.CourtyardTenAlleyFour
open Catalog

def words : List String := ["מה", "לחצר", "שכן", "פרצתה", "בעשר", "תאמר", "במבוי", "שפרצתו", "בארבע"]

abbrev breach4193 (courtyard : Bool) : Nat := if courtyard then 10 else 4

theorem textualCase  :
    ((words.drop 0).take 5 = ["מה", "לחצר", "שכן", "פרצתה", "בעשר"]) ∧
    (breach4193 true = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["תאמר", "במבוי", "שפרצתו", "בארבע"]) ∧
    (breach4193 false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardTenAlleyFour
