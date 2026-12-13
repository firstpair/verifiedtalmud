import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 105b:7-8. The proposed distinction between Rabbi Yehuda and Rabbi Shimon faces an objection that the act may be destructive.
MODEL: Test the constructive prerequisite and own-purpose requirement only, independent of the later ethical question.
-/
namespace Talmud.ConstructiveAngerQuestion
open Catalog

def test (v : Person) (constructive own : Prop) := v=«rabbi-yehudah-b-ilai» ∧ constructive ∨ v=«shimon-bar-yochai» ∧ constructive ∧ own

theorem criterion (c o : Prop) :
    test «rabbi-yehudah-b-ilai» c o ∧ ¬test «shimon-bar-yochai» c o ↔ c ∧ ¬o := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c o : Prop) :
    (test «rabbi-yehudah-b-ilai» c o ↔ test «shimon-bar-yochai» c o) ↔ (c → o) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ConstructiveAngerQuestion
