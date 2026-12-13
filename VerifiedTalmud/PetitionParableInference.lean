import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:4:6. The contrasting fast outcomes of Rabbi Eliezer and Rabbi Akiva are interpreted through the king who prolongs the welcome petition.
MODEL: Test Akiva’s alternative to ranking worth by speed. Let x and y mark immediate response in narrative order, a and b willingness to prolong the respective audience. Assume the parable’s two contrasting responses, without a general claim about merit.
-/
namespace Talmud.PetitionParableInference
open Catalog

def test (v w : Person) (x y a b : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-akiva» ∧ ((x ↔ ¬a) ∧ (y ↔ ¬b) ∧ ¬(x ↔ y))

theorem criterion (a b : Prop) :
    test «rabbi-eliezer-b-hyrcanus» «rabbi-akiva» False True a b ↔ a ∧ ¬b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (x y a b : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-akiva» x y a b) :
    ((x → y) ↔ (b → a)) ∧ ¬((x → y) ↔ (a → b)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.PetitionParableInference
