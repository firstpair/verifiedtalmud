import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 65b:10-11. Rabbi Eliezer infers a lighter override from a heavier one. Rabbi Yehoshua adduces a festival counterexample.
MODEL: Compare the proposed unrestricted implication with the cited counterpattern, without deciding the Passover case from the counterexample.
-/
namespace Talmud.FestivalCounterargument
open Catalog

def test (v : Person) (heavy light : Prop) := (v=«rabbi-eliezer-b-hyrcanus» ∧ (heavy → light)) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ heavy ∧ ¬light)

theorem criterion (h l : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» h l ↔ ¬test «rabbi-yehoshua-b-hananyah» h l) ∧ ¬(test «rabbi-eliezer-b-hyrcanus» h l ∧ test «rabbi-yehoshua-b-hananyah» h l) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (h l a b : Prop) (x : test «rabbi-yehoshua-b-hananyah» h l) (k : test «rabbi-eliezer-b-hyrcanus» a b) :
    ¬((h ↔ a) ∧ (l ↔ b)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.FestivalCounterargument
