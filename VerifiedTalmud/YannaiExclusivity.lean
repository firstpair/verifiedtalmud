import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 20a:1-3. Rabbi Yannai invokes the reciprocal exclusion in the mishna.
MODEL: One candidate is tested against the two validity classes. Mutual exclusion alone need not make them exhaustive.
-/
namespace Talmud.YannaiExclusivity
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yannai» ∧ (a → ¬b) ∧ (b → ¬a)

theorem criterion (a b : Prop) :
    test «rabbi-yannai» a b ∧ (a ∨ b) ↔ (a ∧ ¬b) ∨ (b ∧ ¬a) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : test «rabbi-yannai» a b) :
    (¬a ↔ b) ↔ a ∨ b := by
  simp [test] at * <;> grind

end Talmud.YannaiExclusivity
