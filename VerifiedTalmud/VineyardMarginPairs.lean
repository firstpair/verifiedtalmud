import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:1:1. The two schools propose distinct widths for a central clearing and for the outer margin.
MODEL: Compare minimum whole cubits in both zones, requiring both proposed widths met independently.
-/
namespace Talmud.VineyardMarginPairs
open Catalog

def test (c m : Nat) := 16≤c ∧ 12≤m ∧ ¬(24≤c ∧ 16≤m)

theorem criterion (c m : Nat) :
    test c m ↔ (16≤c ∧ c<24 ∧ 12≤m) ∨ (24≤c ∧ 12≤m ∧ m<16) := by
  simp [test] at * <;> grind

theorem boundary (c m : Nat) (h : test c m) :
    24≤c+8 ∧ 16≤m+4 ∧ 28≤c+m := by
  simp [test] at * <;> grind

end Talmud.VineyardMarginPairs
