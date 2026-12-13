import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:3:2. Rabbi Yirmeyah reads the rule generally while Rabbi Yose restricts it to lineage.
MODEL: Model the disputed license for an otherwise eligible case where the bar is inherited or bodily. Track causes independently for a logical comparison.
-/
namespace Talmud.FamilyLimitOnGeneralRule
open Catalog

def test (v : Person) (f b : Prop) := v=«rabbi-yirmeyah» ∧ (f ∨ b)

theorem criterion (f b : Prop) :
    test «rabbi-yirmeyah» f b ∧ ¬f ↔ b ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f b : Prop) :
    (test «rabbi-yirmeyah» f b ↔ f) ↔ (b → f) := by
  simp [test] at * <;> grind

end Talmud.FamilyLimitOnGeneralRule
