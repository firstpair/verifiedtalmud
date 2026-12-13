import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 83a:11. Rav Geviha presents Rav Ashi with the visible-root vineyard comparison.
MODEL: Hold all features of the three layered vines fixed and read the quoted four to eight cubits inclusively, in whole cubits. Do not identify which Elazar ben Tzadok is cited or extend to sales.
-/
namespace Talmud.LayeredVineComparison
open Catalog

def test (v w : Person) (d : Nat) := v=«rav-geviha-of-bei-katil» ∧ w=«rav-ashi» ∧ (4≤d ∧ d≤8)

theorem criterion (d x : Nat) (q : test «rav-geviha-of-bei-katil» «rav-ashi» d) :
    test «rav-geviha-of-bei-katil» «rav-ashi» (d+x) ↔ x≤8-d := by
  simp [test,«rav-geviha-of-bei-katil»,«rav-ashi»] at * <;> grind

theorem boundary (d x : Nat) (q : test «rav-geviha-of-bei-katil» «rav-ashi» d) :
    test «rav-geviha-of-bei-katil» «rav-ashi» (d+x) ∧ test «rav-geviha-of-bei-katil» «rav-ashi» (d-x) → x≤2 ∧ (x=2 → d=6) := by
  simp [test,«rav-geviha-of-bei-katil»,«rav-ashi»] at * <;> grind

end Talmud.LayeredVineComparison
