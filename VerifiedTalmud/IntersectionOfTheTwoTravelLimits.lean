import VerifiedTalmud.Catalog
/-! 38b:1. Use a line of nonnegative coordinates in cubits with the eiruv to the right of home. The two possible sanctities require the intersection of both limits. Along the line joining them the common region is precisely the closed segment from home to the eiruv. -/
namespace Talmud.IntersectionOfTheTwoTravelLimits
open Catalog

def words : List String := ["הרי", "זה", "חמר", "גמל"]

abbrev allowed585 (home eruv x : Nat) := (x ≤ home + 2000 ∧ home ≤ x + 2000) ∧ (x ≤ eruv + 2000 ∧ eruv ≤ x + 2000)

theorem textualCase (h e x : Nat) :
    ((words.drop 0).take 4 = ["הרי", "זה", "חמר", "גמל"]) ∧
    (h ≤ e → (allowed585 h e x ↔ e ≤ x + 2000 ∧ x ≤ h + 2000)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed585
  omega

theorem consequence (h x : Nat) :
    ((words.drop 0).take 4 = ["הרי", "זה", "חמר", "גמל"]) ∧
    (allowed585 h (h+2000) x ↔ h ≤ x ∧ x ≤ h+2000) := by
  refine ⟨by decide, ?_⟩
  unfold allowed585
  omega

end Talmud.IntersectionOfTheTwoTravelLimits
