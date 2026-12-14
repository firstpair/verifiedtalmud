import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45a:17. Rav Yehuda and Rava give alternative advice on marriage for the disputed lineage.
MODEL: Compare compliance with the reported alternatives of concealment, relocation and marrying within the same group. Advice does not impose a new legal prohibition.
-/
namespace Talmud.AdviceDisjunction
open Catalog

def test (v : Person) (c l g : Prop) := (v=«rav-yehudah-b-yechezkel» ∧ (c ∨ g)) ∨ (v=«rava» ∧ (l ∨ g))

theorem criterion (c l g : Prop) :
    test «rav-yehudah-b-yechezkel» c l g ∧ test «rava» c l g ↔ g ∨ (c ∧ l) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rava»] at * <;> grind

theorem boundary (c l g : Prop) :
    test «rav-yehudah-b-yechezkel» c l g ∧ ¬test «rava» c l g ↔ c ∧ ¬l ∧ ¬g := by
  simp [test,«rav-yehudah-b-yechezkel»,«rava»] at * <;> grind

end Talmud.AdviceDisjunction
