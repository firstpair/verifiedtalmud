import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 93b:4. Rav Naḥman bar Yitzḥak adduces the two indispensable collaborators in the deer case.
MODEL: Hold inability to complete alone fixed. Compare a shared positive unit threshold against requiring one separately for each collaborator.
-/
namespace Talmud.SharedMeasure
open Catalog

def test (v : Person) (done unit : Nat) := v=«rav-nahman-b-yitzhak» ∧ unit≤done

theorem gap (d u : Nat) :
    test «rav-nahman-b-yitzhak» d u ∧ d<2*u ↔ d≥u ∧ d-u<u := by
  simp [test] at * <;> omega

theorem sourceCase (u : Nat) :
    test «rav-nahman-b-yitzhak» u u ∧ u<2*u ↔ 0<u := by
  simp [test] at * <;> omega

end Talmud.SharedMeasure
