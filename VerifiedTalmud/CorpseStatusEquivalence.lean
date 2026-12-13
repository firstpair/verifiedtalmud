import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 56b:7. Rabbi Eliezer reports Rabbi Yehoshua’s matching criteria for the nazir’s obligation and the Temple entry consequence.
MODEL: Restrict both tests to the specified corpse impurity and hold all other conditions fixed.
-/
namespace Talmud.CorpseStatusEquivalence
open Catalog

def test (v w : Person) (s t : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (s → t) ∧ (¬s → ¬t)

theorem criterion (s t : Prop) (h : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» s t) :
    (t → s) ∧ (¬t → ¬s) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (s t u : Prop) (h : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» s t) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» s u) :
    (t ↔ u) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.CorpseStatusEquivalence
