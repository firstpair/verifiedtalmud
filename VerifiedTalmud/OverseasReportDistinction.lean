import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 38b:17-19. Rabban Shimon ben Gamliel extends retention from captive to abandoned estates.
MODEL: Fix a relative in possession. Use the number of known overseas assets with news of death, without news, and assets of unknown destination. Leave the last outside both permissions.
-/
namespace Talmud.OverseasReportDistinction
open Catalog

def test (v : Person) (r n u p : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (p=r+n ∧ p≤r+n+u)

theorem criterion (r n u p : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» r n u p) :
    p-r=n ∧ r+n+u-p=u := by
  simp [test] at * <;> grind

theorem boundary (r n u p k : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» r n u p) (s : k≤n) :
    test «rabban-shimon-b-gamliel-(ii)» (r+k) (n-k) u p ∧ (test «rabban-shimon-b-gamliel-(ii)» r (n-k) (u+k) p ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.OverseasReportDistinction
