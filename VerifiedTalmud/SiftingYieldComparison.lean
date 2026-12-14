import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 76b:4-7. One tenth of an ephah of new barley and two of new wheat each require three seah, while the older wheat gives twenty-four from twenty-four.
MODEL: Scale by whole batches using the stated inputs and outputs, distinguishing quantities of grain from quantities of flour.
-/
namespace Talmud.SiftingYieldComparison
open Catalog

def test (b n o i y : Nat) := i=3*b+3*n+24*o ∧ y=b+2*n+24*o

theorem criterion (b n o i y : Nat) (h : test b n o i y) :
    i-y=2*b+n ∧ (i=y ↔ b=0 ∧ n=0) := by
  simp [test] at * <;> grind

theorem boundary (b n o i y k : Nat) (h : test b n o i y) (q : k≤b) :
    test (b-k) (n+k) o i (y+k) := by
  simp [test] at * <;> grind

end Talmud.SiftingYieldComparison
