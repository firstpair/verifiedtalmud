import VerifiedTalmud.Catalog
/-! 67a:10. No. The whole mishna. -/
namespace Talmud.NotTheWholeMishnasLayout
open Catalog

def words : List String := ["לא", "כך", "הצעה", "של", "כולה", "משנה"]

abbrev layout3895 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "כך"]) ∧
    (layout3895 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["הצעה", "של", "כולה", "משנה"]) ∧
    (layout3895 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotTheWholeMishnasLayout
