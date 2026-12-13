import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 66b:2-3. Rabbi Yose and Rabbi Nehorai prefer the respondent. Another teaching gives priority in time to the speaker.
MODEL: Distinguish merit scores from receipt times. This tests consistency of the two comparisons, not historical harmonization.
-/
namespace Talmud.ResponseRank
open Catalog

def test (v : Person) (speaker response : Nat) := (v=«rabbi-yose-b-chalafta» ∨ v=«rabbi-nehorai») ∧ speaker<response

theorem compatible (a b x y : Nat) (h : a<b) (k : test «rabbi-yose-b-chalafta» x y) :
    test «rabbi-nehorai» x y ∧ a+1≤b ∧ x+1≤y := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-nehorai»] at * <;> omega

theorem conflation (a b : Nat) (h : test «rabbi-yose-b-chalafta» a b) :
    ¬test «rabbi-nehorai» b a := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-nehorai»] at * <;> omega

end Talmud.ResponseRank
