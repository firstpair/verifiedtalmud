import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:9:7. The two explanations give one in sixty and one in a hundred without identifying speakers here.
MODEL: Compare the strict dilution conditions in units of total mixture per positive portion. Leave equality to the specified convention.
-/
namespace Talmud.FlavorRatioWindow
open Catalog

def test (p n : Nat) := 60*p<n ∧ n≤100*p

theorem criterion (p n : Nat) (h : test p n) :
    0<p ∧ n-60*p≤40*p := by
  simp [test] at * <;> grind

theorem boundary (p n k : Nat) (h : test p n) :
    test p (n+k) ↔ k≤100*p-n := by
  simp [test] at * <;> grind

end Talmud.FlavorRatioWindow
