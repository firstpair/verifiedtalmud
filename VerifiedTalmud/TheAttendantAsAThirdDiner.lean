import VerifiedTalmud.Catalog
/-! 45a:16. The distinction refers to the attendant in 45a:15. With two diners he may join without asking. With three he needs permission. In the two cases tested, only joining two creates a group of three. The continuation at 45b:1 explains why they welcome the obligation. -/
namespace Talmud.TheAttendantAsAThirdDiner
open Catalog

def words : List String := ["שאני", "התם"]

abbrev joins2047 (two permission : Bool) := two || permission

theorem textualCase (p : Bool) :
    ((words.drop 0).take 2 = ["שאני", "התם"]) ∧
    (joins2047 true p ≠ joins2047 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t p : Bool) :
    ((words.drop 0).take 2 = ["שאני", "התם"]) ∧
    (joins2047 t p = true ∧ p = false ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.TheAttendantAsAThirdDiner
