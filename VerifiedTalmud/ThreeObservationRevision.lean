import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 20b:20-22. Rabbi’s final assessment rests on observing continued change rather than imagining an earlier moist appearance.
MODEL: Use an illustrative ordered intensity scale for the revised explanation, with the first sample at or above a cutoff, the morning below, and further observed fading. No historical measurements or diagnostic rule are asserted.
-/
namespace Talmud.ThreeObservationRevision
open Catalog

def test (v : Person) (n a b k : Nat) := v=«rabi» ∧ (k≤n ∧ a<k ∧ b<a)

theorem criterion (n a b k : Nat) (q : test «rabi» n a b k) :
    2≤n-b ∧ k-b≤n-b ∧ 0<k-b := by
  simp [test] at * <;> grind

theorem boundary (n a b : Nat) :
    test «rabi» n a b (a+1) ↔ b<a ∧ a<n := by
  simp [test] at * <;> omega

end Talmud.ThreeObservationRevision
