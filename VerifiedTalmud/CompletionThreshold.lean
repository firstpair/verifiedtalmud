import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:12. Rabbi Shimon ben Elazar contrasts completion with the initial any-amount rule.
MODEL: Fix a positive amount required to finish one task in integral units.
-/
namespace Talmud.CompletionThreshold
open Catalog

def test (v : Person) (n x : Nat) := v=«rabbi-shimon-b-elazar» ∧ (0<n ∧ n≤x)

theorem criterion (n x : Nat) (h : 0<n) :
    0<x ∧ ¬test «rabbi-shimon-b-elazar» n x ↔ 0<x ∧ x<n := by
  simp [test] at * <;> grind

theorem boundary (n x k : Nat) (_h : 0<x) (_q : ¬test «rabbi-shimon-b-elazar» n x) (r : 0<n) :
    test «rabbi-shimon-b-elazar» n (x+k) ↔ n-x≤k := by
  simp [test] at * <;> grind

end Talmud.CompletionThreshold
