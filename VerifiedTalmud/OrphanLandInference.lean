import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 32b:9. Rava bar Sharshom reports the father’s pledge when Abaye asks about the alleged use of orphan land. His answer continues beyond this paragraph.
MODEL: Distinguish past collateral from a continuing entitlement. Compare two possible expiry dates at an observation after the grant, without assuming the debt or a decision.
-/
namespace Talmud.OrphanLandInference
open Catalog

def test (v : Person) (inquirer : Person) (grant use expiry : Nat) := v=«rava-b-sharshom» ∧ inquirer=«abaye» ∧ grant<expiry ∧ grant≤use ∧ use<expiry

theorem criterion (g u e f : Nat) (h : test «rava-b-sharshom» «abaye» g u e) (k : g<f) :
    ¬test «rava-b-sharshom» «abaye» g u f ↔ f≤u ∧ f<e := by
  simp [test,«rava-b-sharshom»,«abaye»] at * <;> grind

theorem boundary (g u : Nat) :
    (∃ e f, test «rava-b-sharshom» «abaye» g u e ∧ g<f ∧ ¬test «rava-b-sharshom» «abaye» g u f) ↔ g<u := by
  constructor
  · rintro ⟨e,f,h,k,q⟩
    simp [test,«rava-b-sharshom»,«abaye»] at * <;> omega
  · intro h
    exact ⟨u+1,u,by simp [test,«rava-b-sharshom»,«abaye»] <;> omega⟩

end Talmud.OrphanLandInference
