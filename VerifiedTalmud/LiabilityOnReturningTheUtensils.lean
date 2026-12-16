import VerifiedTalmud.Catalog
/-! 31b:3. The utensils are being returned after the intended recipient declined them. The buyer no longer has the benefit that supported borrower liability. The outbound trial confers borrower liability in this case. The return is compared to paid custody. This says nothing about negligence. -/
namespace Talmud.LiabilityOnReturningTheUtensils
open Catalog

def words : List String := ["בחזרה", "פטור", "מפני", "שהוא", "כנושא", "שכר"]

abbrev accident751 (acceptedForTrial refused : Bool) := acceptedForTrial && !refused

theorem textualCase (t : Bool) :
    ((words.drop 0).take 2 = ["בחזרה", "פטור"]) ∧
    (accident751 t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 2).take 4 = ["מפני", "שהוא", "כנושא", "שכר"]) ∧
    (accident751 t false ≠ accident751 t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LiabilityOnReturningTheUtensils
