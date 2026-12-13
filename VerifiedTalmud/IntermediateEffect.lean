import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 104b:13-16. Rabbi’s two-factor comparison distinguishes partial consecration from none and from completion.
MODEL: Use the three explicitly reported order-sensitive profiles, scored zero, one and two. No quantitative meaning is given to partial status.
-/
namespace Talmud.IntermediateEffect
open Catalog

def test (v : Person) (first second score : Nat) := v=«rabi» ∧ first≤1 ∧ second≤1 ∧ 1≤first+second ∧ score=2*first+second-1

theorem recover (x y n : Nat) (h : test «rabi» x y n) :
    x=(n+1)/2 ∧ y=(n+1)%2 := by
  simp [test] at * <;> omega

theorem asymmetric (x y n k : Nat) (h : test «rabi» x y n) (p : test «rabi» y x k) :
    (n=k ↔ x=y) ∧ (n>k ↔ x=1 ∧ y=0) := by
  simp [test] at * <;> omega

end Talmud.IntermediateEffect
