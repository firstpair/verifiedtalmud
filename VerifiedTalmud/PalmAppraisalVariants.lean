import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 59a:17-18. Pappa and Huna son of Joshua are reported assessing the palm within sixty units or within its patch.
MODEL: Treat the appraisal as the fall in the surrounding plot value. Test a larger valuation adding possibly different amounts to both valuations, without equating the textual versions.
-/
namespace Talmud.PalmAppraisalVariants
open Catalog

def test (v : Person) (partner : Person) (before after loss : Nat) := v=«rav-pappa» ∧ partner=«rav-huna-b-r-yehoshua» ∧ before=after+loss

theorem criterion (b a l x y : Nat) (_h : test «rav-pappa» «rav-huna-b-r-yehoshua» b a l) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» (b+x) (a+y) l ↔ x=y := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (b a l x y k : Nat) (_h : test «rav-pappa» «rav-huna-b-r-yehoshua» b a l) (_m : test «rav-pappa» «rav-huna-b-r-yehoshua» (b+x) (a+y) k) :
    l<k ↔ y<x := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.PalmAppraisalVariants
