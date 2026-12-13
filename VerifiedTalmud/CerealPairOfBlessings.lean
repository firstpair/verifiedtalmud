import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:22. Rabbi Yaakov bar Idi reports the two blessing requirements for the specified cooked cereal of the Five Kinds.
MODEL: Let c denote the specified preparation and f inclusion in the five grains. Test compliance with this instruction for opening m and concluding a. Leave unrelated foods unclassified.
-/
namespace Talmud.CerealPairOfBlessings
open Catalog

def test (v : Person) (c f m a : Prop) := v=«rabbi-yaakov-b-idi» ∧ ((c ∧ f → m ∧ a))

theorem criterion (c f m a : Prop) (h : test «rabbi-yaakov-b-idi» c f m a) (k : c) (q : ¬a) :
    ¬f ∧ ¬test «rabbi-yaakov-b-idi» c True m a := by
  simp [test] at * <;> grind

theorem boundary (c f m : Prop) :
    test «rabbi-yaakov-b-idi» c f m True ∧ ¬test «rabbi-yaakov-b-idi» c f m False ↔ c ∧ f ∧ m := by
  simp [test] at * <;> grind

end Talmud.CerealPairOfBlessings
