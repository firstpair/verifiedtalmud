import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 18a:9-10. Rabbi Yehuda HaNasi’s eighth-day renewal collapses the proposed gap between distinct impurity and offering opportunity.
MODEL: Use integer days since each onset, taking day eight as first eligibility in both tests. Compare equality against an earlier hypothetical renewal without settling the competing view.
-/
namespace Talmud.RenewalOpportunityWindow
open Catalog

def test (v : Person) (r d : Nat) := v=«rabi» ∧ (r≤d ∧ d<8)

theorem criterion (r : Nat) :
    (∃ d, test «rabi» r d) ↔ r<8 := by
  constructor
  · intro q
    obtain ⟨d,h⟩ := q
    simp [test] at h
    omega
  · intro h
    exact ⟨r,rfl,Nat.le_refl r,h⟩

theorem boundary (d : Nat) :
    ¬test «rabi» 8 d ∧ (test «rabi» 7 d ↔ d=7) := by
  simp [test] at * <;> grind

end Talmud.RenewalOpportunityWindow
