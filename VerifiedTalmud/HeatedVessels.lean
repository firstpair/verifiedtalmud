import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 41a:8. Rabba identifies the antikhi as a stove. Rav Naḥman bar Yitzḥak includes the cauldron and therefore also the stove.
MODEL: Count prohibited vessels in a mixed collection of the two swept types.
-/
namespace Talmud.HeatedVessels
open Catalog

def test (v : Person) (stoves cauldrons : Nat) := if v=«rav-nahman-b-yitzhak» then stoves+cauldrons else stoves

theorem diagnose (s c k : Nat) :
    test «rabbah-b-nachmani» s c ≤ k ∧ k < test «rav-nahman-b-yitzhak» s c ↔ s≤k ∧ k-s<c := by
  simp [test,«rabbah-b-nachmani»,«rav-nahman-b-yitzhak»] at * <;> omega

theorem recover (s c a b : Nat) :
    (test «rabbah-b-nachmani» s c=a ∧ test «rav-nahman-b-yitzhak» s c=b) ↔ a≤b ∧ s=a ∧ c=b-a := by
  simp [test,«rabbah-b-nachmani»,«rav-nahman-b-yitzhak»] at * <;> omega

end Talmud.HeatedVessels
