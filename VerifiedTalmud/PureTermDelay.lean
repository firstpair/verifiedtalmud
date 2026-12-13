import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 4a:2-3. Mar bar Rav Ashi insists on immediate effect. Rav Ashi focuses delay on observance in purity.
MODEL: Compare legal onset with the start of pure observance on an ordered timeline. Deliberate conduct is assumed for the delay objection.
-/
namespace Talmud.PureTermDelay
open Catalog

def test (v : Person) (vow onset pure : Nat) := onset≤pure ∧ ((v=«mar-b-rav-ashi» ∧ onset=vow) ∨ (v=«rav-ashi» ∧ vow<pure))

theorem criterion (v o p : Nat) :
    test «mar-b-rav-ashi» v o p ∧ test «rav-ashi» v o p ↔ v=o ∧ o<p := by
  simp [test,«mar-b-rav-ashi»,«rav-ashi»] at * <;> grind

theorem boundary (v o p : Nat) (h : test «mar-b-rav-ashi» v o p) :
    ¬test «rav-ashi» v o p ↔ o=p := by
  simp [test,«mar-b-rav-ashi»,«rav-ashi»] at * <;> grind

end Talmud.PureTermDelay
