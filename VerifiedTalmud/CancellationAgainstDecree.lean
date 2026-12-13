import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 90b:7. Rabbi recognizes the forbidden cancellation. Rabban Shimon ben Gamliel denies its effect.
MODEL: Compare surviving documents among otherwise valid deliveries and prior attempted cancellations of the specified kind. Exclude additional conditions.
-/
namespace Talmud.CancellationAgainstDecree
open Catalog

def test (v : Person) (intact cancelled remaining : Nat) := (v=«rabi» ∧ remaining=intact) ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ remaining=intact+cancelled)

theorem criterion (i c a b : Nat) (h : test «rabi» i c a) (k : test «rabban-shimon-b-gamliel-(ii)» i c b) :
    b-a=c ∧ (a=b ↔ c=0) := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (i c a b x : Nat) (h : test «rabi» i c a) (k : test «rabban-shimon-b-gamliel-(ii)» i c b) :
    test «rabi» i (c+x) a ∧ test «rabban-shimon-b-gamliel-(ii)» i (c+x) (b+x) := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.CancellationAgainstDecree
