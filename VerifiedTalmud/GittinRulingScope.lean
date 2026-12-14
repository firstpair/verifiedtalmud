import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:10:4. Rabbi Yose bar Hanina asks about chapter scope and the report of Rabbi Yehuda bar Titus selects only the ruling itself.
MODEL: Compare the broader possibility in the question to the selected reading. Track applicability to a candidate in this chapter or elsewhere.
-/
namespace Talmud.GittinRulingScope
open Catalog

def test (v : Person) (c r : Prop) := c ∧ (v=«rabbi-yose-b-chanina» ∨ v=«rebbi-judah-b-titus» ∧ r)

theorem criterion (c r : Prop) :
    test «rabbi-yose-b-chanina» c r ∧ ¬test «rebbi-judah-b-titus» c r ↔ c ∧ ¬r := by
  simp [test,«rabbi-yose-b-chanina»,«rebbi-judah-b-titus»] at * <;> grind

theorem boundary (c r : Prop) (q : test «rabbi-yose-b-chanina» c r) :
    (test «rabbi-yose-b-chanina» c r ↔ test «rebbi-judah-b-titus» c r) ↔ r := by
  simp [test,«rabbi-yose-b-chanina»,«rebbi-judah-b-titus»] at * <;> grind

end Talmud.GittinRulingScope
