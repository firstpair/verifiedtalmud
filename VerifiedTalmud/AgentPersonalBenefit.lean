import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 43a:13. Rava restricts the agency reading he provisionally ascribes to Shammai.
MODEL: If the two interpretive premises support general agency, the agent’s personal enjoyment still excludes transferred liability. Test the putative transfer on this route only, assuming other conditions met.
-/
namespace Talmud.AgentPersonalBenefit
open Catalog

def test (v w : Person) (p d b : Prop) := v=«rava» ∧ w=«shammai» ∧ (p ∧ ¬d ∧ ¬b)

theorem criterion (p d b : Prop) :
    test «rava» «shammai» p d False ∧ ¬test «rava» «shammai» p d b ↔ p ∧ ¬d ∧ b := by
  simp [test,«rava»,«shammai»] at * <;> grind

theorem boundary (p d : Prop) :
    (∀ b : Prop, ¬test «rava» «shammai» p d b) ↔ ¬p ∨ d := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · simp [test] at * <;> grind

end Talmud.AgentPersonalBenefit
