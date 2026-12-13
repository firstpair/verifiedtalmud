import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 25a:24. Rava and Rabbi Zeira differ over counting the roofed portion of a three-unit enclosure.
MODEL: Compare counting all versus deducting the roofed portion in integral beit sea under the two-unit limit. Extend the initial attributions as arithmetic models only, without adjudicating later revisions.
-/
namespace Talmud.RoofAirComparison
open Catalog

def test (v : Person) (n r : Nat) := r≤n ∧ (v=«rava» ∧ n≤2 ∨ v=«rav-zera» ∧ n-r≤2)

theorem criterion (n r : Nat) :
    test «rav-zera» n r ∧ ¬test «rava» n r ↔ 2<n ∧ n-2≤r ∧ r≤n := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

theorem boundary (r : Nat) :
    test «rav-zera» 3 r ∧ ¬test «rav-zera» 3 (r-1) ↔ r=1 := by
  simp [test,«rava»,«rav-zera»] at * <;> grind

end Talmud.RoofAirComparison
