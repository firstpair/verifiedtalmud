import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 19b:18-20. Shmuel explains the disagreement by distinguishing original intention from the thought at performance.
MODEL: For fruit categories identified by arbitrary numbers compare Rabbi Eliezer’s original intention test with Rabbi Yehoshua’s demand that thought also match, on Shmuel’s reading of this case.
-/
namespace Talmud.ForgottenFruitIntention
open Catalog

def test (v : Person) (o t x : Nat) := x=o ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ x=t)

theorem criterion (o t x : Nat) :
    test «rabbi-eliezer-b-hyrcanus» o t x ∧ ¬test «rabbi-yehoshua-b-hananyah» o t x ↔ o=x ∧ o≠t := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (o t : Nat) :
    (∃ x : Nat, test «rabbi-yehoshua-b-hananyah» o t x) ↔ o=t := by
  simp [test, «rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] <;> grind

end Talmud.ForgottenFruitIntention
