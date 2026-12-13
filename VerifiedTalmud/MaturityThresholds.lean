import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 80a:6-8. Rabbi Eliezer combines the two schools’ eighteen and twenty year rules. Shmuel reports a retraction.
MODEL: Compare the cited age rules only before resolving retraction, with absence of signs held fixed. No medical conclusion.
-/
namespace Talmud.MaturityThresholds
open Catalog

def test (v : Person) (male : Bool) (age : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (if male then 20 else 18)≤age

theorem window (a : Nat) :
    test «rabbi-eliezer-b-hyrcanus» false a ∧ ¬test «rabbi-eliezer-b-hyrcanus» true a ↔ a=18 ∨ a=19 := by
  simp [test] at * <;> omega

theorem shift (a b : Nat) :
    (18-a=20-b ∧ ¬test «rabbi-eliezer-b-hyrcanus» false a) ↔ b=a+2 ∧ b<20 := by
  simp [test] at * <;> omega

end Talmud.MaturityThresholds
