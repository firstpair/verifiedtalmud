import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 51b:5-6. Rabbi Yosei maintains one curtain while the Rabbis provide for both possible boundaries of the one-cubit partition.
MODEL: Test whether a single curtain at a fixed coordinate could mark either boundary regardless of the unresolved sanctity. This does not impute the Rabbis’ uncertainty to Rabbi Yosei.
-/
namespace Talmud.CurtainUncertainty
open Catalog

def test (v : Person) (x start width : Nat) := v=«rabbi-yose-b-chalafta» ∧ x=start ∧ x=start+width

theorem robust (x s w : Nat) :
    test «rabbi-yose-b-chalafta» x s w ↔ x=s ∧ w=0 := by
  simp [test] at * <;> omega

theorem oneCubit (x s : Nat) :
    ¬test «rabbi-yose-b-chalafta» x s 1 := by
  simp [test] at * <;> omega

end Talmud.CurtainUncertainty
