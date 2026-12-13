import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 108a:21. Rabbi Yehuda HaNasi objects to using the proceeds of two blemished bulls for one.
MODEL: Restrict to identical two-bull cases with adequate proceeds. Under the restrictive reading all pairs are replaced in full, under the alternative each can independently be combined into a single replacement.
-/
namespace Talmud.RedemptionPairsPreserved
open Catalog

def test (v : Person) (n c r : Nat) := v=«rabi» ∧ (c≤n ∧ r=2*(n-c)+c ∧ c=0)

theorem criterion (n c r : Nat) (h : c≤n) (q : r=2*(n-c)+c) :
    ¬test «rabi» n c r ↔ r<2*n := by
  simp [test] at * <;> grind

theorem boundary (n c r : Nat) (h : c≤n) (q : r=2*(n-c)+c) :
    test «rabi» n 0 (r+c) ∧ 2*n-r=c := by
  simp [test] at * <;> grind

end Talmud.RedemptionPairsPreserved
