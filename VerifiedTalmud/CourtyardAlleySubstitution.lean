import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:8:4. Rabbi Meir calls for both arrangements, the Sages accept alley participation for both domains.
MODEL: Test full coverage under separate courtyard and alley arrangements. Distinguish partial preparation of different courtyards.
-/
namespace Talmud.CourtyardAlleySubstitution
open Catalog

def test (v : Person) (c a : Prop) := v=«rabbi-meir» ∧ (c ∧ a)

theorem criterion (c a : Prop) :
    a ∧ ¬test «rabbi-meir» c a ↔ a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c a b d : Prop) (q : ¬test «rabbi-meir» c a) (h : ¬test «rabbi-meir» b d) :
    test «rabbi-meir» (c ∨ b) (a ∨ d) ↔ (c ∧ d) ∨ (b ∧ a) := by
  simp [test] at * <;> grind

end Talmud.CourtyardAlleySubstitution
