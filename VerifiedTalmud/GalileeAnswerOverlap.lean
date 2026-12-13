import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 28a:2. Rabbi Yose son of Rabbi Yehuda reverses the numbers of heard and unheard answers ascribed to Rabbi Eliezer.
MODEL: Compare both accounts against the same thirty questions without assuming which individual answers changed. Counts x and y are heard in the first only and second only, b and n are heard in both and neither.
-/
namespace Talmud.GalileeAnswerOverlap
open Catalog

def test (v w : Person) (x y b n : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-yose-b-yehudah» ∧ (x+b=12 ∧ y+b=18 ∧ x+y+b+n=30)

theorem criterion (x y b n : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yose-b-yehudah» x y b n) :
    b=n ∧ y=x+6 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (x y b n : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yose-b-yehudah» x y b n) :
    x+y=6+2*x ∧ (x+y=30 ↔ b=0) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.GalileeAnswerOverlap
