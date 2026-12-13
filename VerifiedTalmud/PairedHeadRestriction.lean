import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 74a:5-6. Rabbi Eliezer’s allowance is explained as proceeding in pairs and not singly.
MODEL: Count a disjoint partition of the remainder into exact pairs under the reported restriction. Assume at most one problematic head remains. This does not derive the permission from the count.
-/
namespace Talmud.PairedHeadRestriction
open Catalog

def test (v : Person) (n p : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (n=2*p)

theorem criterion (n p k : Nat) (q : test «rabbi-eliezer-b-hyrcanus» n p) (h : k≤p) :
    test «rabbi-eliezer-b-hyrcanus» (n-2*k) (p-k) ∧ (n-2*k=0 ↔ k=p) := by
  simp [test] at * <;> grind

theorem boundary (n p b : Nat) (q : test «rabbi-eliezer-b-hyrcanus» n p) (h : b≤1) (u : 0<p) :
    p≤n-b ∧ ¬(∃ z : Nat, test «rabbi-eliezer-b-hyrcanus» (n-1) z) := by
  simp [test] at * <;> grind

end Talmud.PairedHeadRestriction
