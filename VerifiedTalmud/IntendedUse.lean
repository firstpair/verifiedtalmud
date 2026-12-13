import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 12b:14-17. Rabbi Yirmeya invokes Rabbi Eliezer’s atypical-use rule. Abaye confines the inference to ordinary use.
MODEL: Compare recognition of intent only. Keep the amount and timing sufficient and allow one of two ordinary uses.
-/
namespace Talmud.IntendedUse
open Catalog

def test (v : Person) (food eat : Prop) := v=«rabbi-yirmeyah» ∨ (food ↔ eat)

theorem mismatch (f e : Prop) :
    (test «rabbi-yirmeyah» f e ∧ ¬test «abaye» f e) ↔ ¬(f ↔ e) := by
  simp [test,«rabbi-yirmeyah»,«abaye»] at * <;> grind

theorem invert (f e : Prop) :
    (test «abaye» f e ↔ test «abaye» (¬f) (¬e)) ∧ test «rabbi-yirmeyah» f (¬e) := by
  simp [test,«rabbi-yirmeyah»,«abaye»] at * <;> grind

end Talmud.IntendedUse
