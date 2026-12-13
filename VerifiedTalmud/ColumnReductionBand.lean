import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 25a:3-4. Rabbah invokes departure from lavud while Rava requires four handbreadths.
MODEL: Assume sufficient height. Measure width in tenths of a handbreadth to retain intermediate cases.
-/
namespace Talmud.ColumnReductionBand
open Catalog

def test (v : Person) (x : Nat) := v=«rabbah-b-nachmani» ∧ 30≤x ∨ v=«rava» ∧ 40≤x

theorem criterion (x : Nat) :
    test «rabbah-b-nachmani» x ∧ ¬test «rava» x ↔ 30≤x ∧ x<40 := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> grind

theorem boundary (x y : Nat) (h : test «rabbah-b-nachmani» x) (q : ¬test «rava» x) :
    0<40-x ∧ 40-x≤10 ∧ (test «rava» (x+y) ↔ 40-x≤y) := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> grind

end Talmud.ColumnReductionBand
