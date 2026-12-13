import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 5:6:5. Rabban Shimon ben Gamliel reports less flow after enlargement and restoration after narrowing.
MODEL: Use comparable integral flow amounts before, during and after the change. No hydraulic law or conversion from the coin comparison is assumed.
-/
namespace Talmud.SiloamFlowReversal
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (b<a ∧ c=a)

theorem criterion (a b c : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» a b c) :
    c-b=a-b ∧ 0<c-b ∧ ¬(a≤b ∧ b≤c) := by
  simp [test] at * <;> grind

theorem boundary (a b c k : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» a b c) :
    test «rabban-shimon-b-gamliel-(ii)» a (b+k) c ↔ k<a-b := by
  simp [test] at * <;> grind

end Talmud.SiloamFlowReversal
