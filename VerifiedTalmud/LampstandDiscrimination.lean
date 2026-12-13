import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:7:8. Eleazar bar Ḥanina reports moving the stand. The discussion distinguishes it from the lamp, excluding both uniform positions.
MODEL: Represent the inferred mixed practice and two uniform alternatives. Use the original’s stand and lamp terminology.
-/
namespace Talmud.LampstandDiscrimination
open Catalog

def test (v : Person) (stand lamp : Prop) := (v=«rebbi-eleazar-b-hanina» ∧ stand ∧ ¬lamp) ∨ (v=«rabbi-meir» ∧ ¬stand ∧ ¬lamp) ∨ (v=«shimon-bar-yochai» ∧ stand ∧ lamp)

theorem criterion (s l : Prop) (h : l → s) :
    (¬test «rabbi-meir» s l ∧ ¬test «shimon-bar-yochai» s l) ↔ test «rebbi-eleazar-b-hanina» s l := by
  simp [test,«rebbi-eleazar-b-hanina»,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s l : Prop) (h : test «rebbi-eleazar-b-hanina» s l) :
    test «shimon-bar-yochai» s True ∧ test «rabbi-meir» False l ∧ ¬test «shimon-bar-yochai» s l ∧ ¬test «rabbi-meir» s l := by
  simp [test,«rebbi-eleazar-b-hanina»,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LampstandDiscrimination
