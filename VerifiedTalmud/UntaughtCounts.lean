import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 68a:4-6. Rabbi Eliezer recounts three hundred rulings in one subject and either three hundred or three thousand in another.
MODEL: Sum the two distinct reported bodies of teaching, not numbers of students or questions.
-/
namespace Talmud.UntaughtCounts
open Catalog

def test (v : Person) (second total : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (second=300 ∨ second=3000) ∧ total=300+second

theorem range (s t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» s t) :
    t=600 ∨ t=3300 := by
  simp [test] at * <;> omega

theorem dominance (s t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» s t) :
    t<2*s ↔ t=3300 := by
  simp [test] at * <;> omega

end Talmud.UntaughtCounts
