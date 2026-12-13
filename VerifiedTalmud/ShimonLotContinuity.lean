import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 39a:15. During Shimon the Just’s forty years the lot consistently rose in the right hand but the later period included both outcomes.
MODEL: Count one draw per year and take a later observation interval that actually contains both outcomes. Let n count later years and r and l count right and left draws over the whole span.
-/
namespace Talmud.ShimonLotContinuity
open Catalog

def test (v : Person) (n r l : Nat) := v=«shimon-hatzaddik» ∧ (40<r ∧ 0<l ∧ r+l=40+n)

theorem criterion (n r l : Nat) (h : test «shimon-hatzaddik» n r l) :
    2≤n ∧ 41≤r ∧ l<n := by
  simp [test] at * <;> omega

theorem boundary (n r l : Nat) (h : test «shimon-hatzaddik» n r l) :
    (r=l → 42≤n) ∧ (n=42 → (r=l ↔ r=41)) := by
  simp [test] at * <;> omega

end Talmud.ShimonLotContinuity
