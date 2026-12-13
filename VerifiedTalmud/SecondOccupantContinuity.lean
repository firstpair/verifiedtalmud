import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107a:1. Rav’s permission is tested by Rav Nahman bar Yitzhak through a second occupant who maintains the existing state.
MODEL: Use ordered times for onset, overlap and departure, with the second presence continuing after departure. Test only continuous prior coverage.
-/
namespace Talmud.SecondOccupantContinuity
open Catalog

def test (v w : Person) (a b c : Nat) := v=«rav» ∧ w=«rav-nahman-b-yitzhak» ∧ (a≤b ∧ b≤c)

theorem criterion (a b c : Nat) (h : test «rav» «rav-nahman-b-yitzhak» a b c) :
    b-a+(c-b)=c-a ∧ b-a≤c-a := by
  simp [test,«rav»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a b c k : Nat) (q : test «rav» «rav-nahman-b-yitzhak» a b c) :
    test «rav» «rav-nahman-b-yitzhak» a (b+k) c ↔ k≤c-b := by
  simp [test,«rav»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.SecondOccupantContinuity
