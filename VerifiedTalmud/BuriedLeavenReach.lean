import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:2:1. Rabban Shimon ben Gamliel tests whether a dog can reach buried leaven.
MODEL: Use a discrete monotone search-depth model, with equality reachable. No particular depth is asserted.
-/
namespace Talmud.BuriedLeavenReach
open Catalog

def test (v : Person) (depth reach : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ¬depth≤reach

theorem criterion (d r k : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» (d+k) r ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d r ↔ d≤r ∧ r-d<k := by
  simp [test] at * <;> grind

theorem boundary (d r k : Nat) (_h : test «rabban-shimon-b-gamliel-(ii)» d r) :
    ¬test «rabban-shimon-b-gamliel-(ii)» d (r+k) ↔ d-r≤k := by
  simp [test] at * <;> grind

end Talmud.BuriedLeavenReach
