import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 10:4:2. The discussion contrasts a maintenance explanation for Rabbi Eliezer with Rabbi Yohanan’s entry requirement.
MODEL: Compare two necessary screens for the husband, holding other conditions fixed without interpreting the ambiguous second support arrangement.
-/
namespace Talmud.SupportVersusEntry
open Catalog

def test (v : Person) (s e : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ s ∨ v=«rabbi-yochanan-b-napacha» ∧ e

theorem criterion (s e : Prop) :
    test «rabbi-eliezer-b-hyrcanus» s e ∧ ¬test «rabbi-yochanan-b-napacha» s e ↔ s ∧ ¬e := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s e : Prop) (q : s → e) :
    (test «rabbi-eliezer-b-hyrcanus» s e ↔ test «rabbi-yochanan-b-napacha» s e) ↔ (e → s) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SupportVersusEntry
