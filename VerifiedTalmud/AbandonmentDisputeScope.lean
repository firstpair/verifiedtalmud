import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 29b:7. The discussion places the dispute about abandonment under the Sages, leaving Rabbi Meir’s liability intact.
MODEL: Fix damage from an abandoned hazard. Compare liability counts for ordinary and unavoidable cases under the common premise, narrow exemption and broad exemption.
-/
namespace Talmud.AbandonmentDisputeScope
open Catalog

def test (v : Person) (o u n : Nat) := v=«rabbi-meir» ∧ (n=o+u)

theorem criterion (o u n : Nat) (h : test «rabbi-meir» o u n) :
    n-o=u ∧ (n=o ↔ u=0) := by
  simp [test] at * <;> grind

theorem boundary (o u n : Nat) (h : test «rabbi-meir» o u n) :
    0<o ∧ o<n ↔ 0<o ∧ 0<u := by
  simp [test] at * <;> grind

end Talmud.AbandonmentDisputeScope
