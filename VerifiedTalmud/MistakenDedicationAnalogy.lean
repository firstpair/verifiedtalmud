import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 23a:8-10. The comparison of Rabbi Eliezer and Rabbi Yehoshua connects a protective vow to whether mistaken consecration stands.
MODEL: Use e for effective mistaken dedication, r for release available and b for requiring the protective vow. Reconstruct the reported comparison only within the stipulated divorce case.
-/
namespace Talmud.MistakenDedicationAnalogy
open Catalog

def test (v : Person) (e r b : Prop) := (v=«rabbi-eliezer-b-hyrcanus» ∧ e ∨ v=«rabbi-yehoshua-b-hananyah» ∧ ¬e) ∧ (r ↔ ¬e) ∧ (b ↔ ¬r)

theorem criterion (e r b : Prop) (q : test «rabbi-eliezer-b-hyrcanus» e r b ∨ test «rabbi-yehoshua-b-hananyah» e r b) :
    (e ↔ b) ∧ (test «rabbi-yehoshua-b-hananyah» e r b ↔ r) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (e r b : Prop) (q : test «rabbi-eliezer-b-hyrcanus» e r b) :
    test «rabbi-yehoshua-b-hananyah» (¬e) (¬r) (¬b) ∧ ¬test «rabbi-yehoshua-b-hananyah» (¬e) r b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.MistakenDedicationAnalogy
