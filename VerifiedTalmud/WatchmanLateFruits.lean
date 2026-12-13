import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:1:10. Rabbi allows the late fruit after abandonment while Rabbi Yohanan questions abandonment in light of the watchman.
MODEL: Model the objection by treating a protest directed to a specific reserved basket as evidence against inferred abandonment. Keep a general watch distinct in light of the garden comparison.
-/
namespace Talmud.WatchmanLateFruits
open Catalog

def test (v : Person) (a p b : Prop) := a ∧ (v=«rabi» ∨ (v=«rabbi-yochanan-b-napacha» ∧ ¬(p ∧ b)))

theorem criterion (a p b : Prop) :
    (test «rabi» a p b ∧ ¬test «rabbi-yochanan-b-napacha» a p b) ↔ a ∧ p ∧ b := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a p b : Prop) (h : test «rabi» a p b) :
    test «rabbi-yochanan-b-napacha» a p False ∧ (test «rabbi-yochanan-b-napacha» a True b ↔ ¬b) := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.WatchmanLateFruits
