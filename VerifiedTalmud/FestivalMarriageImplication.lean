import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:5:3. Rabbi Yohanan’s transmitted restriction applies to those commanded in procreation, in response to a question involving a slave.
MODEL: Use only a one-way condition on festival marriage. The independent question of who is commanded remains a premise and no permission follows from silence.
-/
namespace Talmud.FestivalMarriageImplication
open Catalog

def test (v : Person) (c f p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((c ∧ f → ¬p))

theorem criterion (c f p : Prop) (h : test «rabbi-yochanan-b-napacha» c f p) (q : p) :
    (c → ¬f) ∧ (f → ¬c) := by
  simp [test] at * <;> grind

theorem boundary (c f : Prop) :
    test «rabbi-yochanan-b-napacha» c f True ∧ test «rabbi-yochanan-b-napacha» c f False ↔ ¬c ∨ ¬f := by
  simp [test] at * <;> grind

end Talmud.FestivalMarriageImplication
