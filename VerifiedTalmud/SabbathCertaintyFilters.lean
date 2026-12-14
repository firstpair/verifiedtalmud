import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:1:14. Rabbi Yehuda dissents regarding one status where the initial reading denies Sabbath precedence.
MODEL: Compare that exception while retaining the independent twilight exclusion. Assume no other doubts. This models joint application of the textual tests only.
-/
namespace Talmud.SabbathCertaintyFilters
open Catalog

def test (v : Person) (t a r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬t ∧ (a → r))

theorem criterion (t a : Prop) :
    test «rabbi-yehudah-b-ilai» t a True ∧ ¬test «rabbi-yehudah-b-ilai» t a False ↔ ¬t ∧ a := by
  simp [test] at * <;> grind

theorem boundary (t r : Prop) :
    (test «rabbi-yehudah-b-ilai» t True r ↔ test «rabbi-yehudah-b-ilai» t False r) ↔ t ∨ r := by
  simp [test] at * <;> grind

end Talmud.SabbathCertaintyFilters
