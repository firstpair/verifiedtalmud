import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 60a:2-3. Rami bar Ezekiel reports Samuel’s recognition test in place of a fixed age.
MODEL: Compare the individual recognition outcome r with any proposed common cutoff c at age a. The predicate marks agreement with the proposed test for that child, without assigning actual ages or treating recognition as exclusively visual.
-/
namespace Talmud.RecognitionAgainstAge
open Catalog

def test (v w : Person) (r : Prop) (a c : Nat) := v=«rami-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (r ↔ c≤a)

theorem criterion (a b k : Nat) (h : a≤b) :
    ¬(test «rami-b-yechezkel» «shmuel-(amora)» True a k ∧ test «rami-b-yechezkel» «shmuel-(amora)» False b k) := by
  simp [test,«rami-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b k : Nat) :
    test «rami-b-yechezkel» «shmuel-(amora)» False a k ∧ test «rami-b-yechezkel» «shmuel-(amora)» True b k ↔ a<k ∧ k≤b := by
  simp [test,«rami-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.RecognitionAgainstAge
