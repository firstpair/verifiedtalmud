import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:1:4. Symmachos reports two units in Meir’s name in the intermediate generation case, against a single unit.
MODEL: Use the two linked names as reporter and authority. Contrast counting two relations with counting a single act, restricted to complete repetitions of this example.
-/
namespace Talmud.OverlappingLiabilityCounts
open Catalog

def test (v : Person) (teacher : Person) (repetitions relations acts : Nat) := v=«sumkhos» ∧ teacher=«rabbi-meir» ∧ relations=2*repetitions ∧ acts=repetitions

theorem criterion (r a b : Nat) (_h : test «sumkhos» «rabbi-meir» r a b) :
    a=b ↔ r=0 := by
  simp [test,«sumkhos»,«rabbi-meir»] at * <;> grind

theorem boundary (r a b : Nat) (_h : test «sumkhos» «rabbi-meir» r a b) (x y z : Nat) (_k : test «sumkhos» «rabbi-meir» x y z) :
    a=z ↔ x=r+r := by
  simp [test,«sumkhos»,«rabbi-meir»] at * <;> grind

end Talmud.OverlappingLiabilityCounts
