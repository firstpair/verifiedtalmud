import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 90a:11-12. Rava’s reported attribution to Rabbi Eliezer treats an exclusive interest as necessary in the shared cases.
MODEL: Use a positive whole of ownership units split between the claimant and other interests, including a free share. Test exclusivity alone.
-/
namespace Talmud.ExclusiveInterestFractions
open Catalog

def test (v w : Person) (t x y : Nat) := v=«rava» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (0<t ∧ x+y=t ∧ x=t)

theorem criterion (t x y : Nat) (q : x+y=t) (h : 0<t) :
    test «rava» «rabbi-eliezer-b-hyrcanus» t x y ↔ y=0 := by
  simp [test,«rava»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (t x y : Nat) (q : 0<t) :
    ¬(test «rava» «rabbi-eliezer-b-hyrcanus» t x y ∧ test «rava» «rabbi-eliezer-b-hyrcanus» t y x) := by
  simp [test,«rava»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.ExclusiveInterestFractions
