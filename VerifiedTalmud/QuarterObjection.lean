import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 93a:3-5. The challenge under Rav’s majority principle predicts half damage for the fetus. The answer preserves causal doubt and halves that share again.
MODEL: Use quarters of the actual damage. Compare the rejected inference with the recovered award while retaining half for the cow.
-/
namespace Talmud.QuarterObjection
open Catalog

def test (v : Person) (majorityOnly : Bool) (cow fetus : Nat) := 2*cow+(if v=«rav» ∧ majorityOnly then 2*fetus else fetus)

theorem gap (c f : Nat) :
    test «rav» true c f-test «rav» false c f=f := by
  simp [test] at * <;> omega

theorem bounds (c f : Nat) :
    test «rav» true c f≤2*test «rav» false c f ∧ (test «rav» true c f=2*test «rav» false c f ↔ c=0) := by
  simp [test] at * <;> omega

end Talmud.QuarterObjection
