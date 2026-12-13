import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 91b:9-12. Abaye distinguishes the creditor’s full cash alternative from a loss to orphans.
MODEL: Scale the two equal tracts and compare an offer of the full debt with recovery of either one or both at face value. Separate the later recourse question.
-/
namespace Talmud.TwoTractsOffer
open Catalog

def test (v : Person) (tract cash : Nat) := v=«abaye» ∧ cash=2*tract

theorem indifference (p c : Nat) (h : test «abaye» p c) :
    c-p=p ∧ (c=p ↔ p=0) := by
  simp [test] at * <;> omega

theorem alternative (p c accepted : Nat) (h : test «abaye» p c) :
    max c accepted=2*p ↔ accepted≤c := by
  simp [test] at * <;> omega

end Talmud.TwoTractsOffer
