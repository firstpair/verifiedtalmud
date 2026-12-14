import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 135b:3-4. Rabbi and Rabban Shimon ben Gamliel differ about locating the obligated share after division.
MODEL: Model two positive equal portions of size k. Compare a mixed attribution with a fully localized obligation. Track quantities only, abstracting from the mechanics of separation.
-/
namespace Talmud.MixedHarvestConservation
open Catalog

def test (v : Person) (k x y : Nat) := 0<k ∧ x+y=k ∧ ((v=«rabi» ∧ 0<x ∧ 0<y) ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ x=k))

theorem criterion (k x y : Nat) (h : test «rabi» k x y) :
    x<k ∧ y<k ∧ test «rabban-shimon-b-gamliel-(ii)» k (x+y) 0 := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (k x y : Nat) (h : test «rabi» k x y) :
    (x=y → k=2*x) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» k x y ∧ ¬test «rabban-shimon-b-gamliel-(ii)» k y x := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.MixedHarvestConservation
