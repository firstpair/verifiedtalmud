import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125a:7. Rabbi Yehuda tests heating from below that reaches the top. The Sages accept heating by any route.
MODEL: Restrict to the oven in the stated setting and compare the qualifying heating routes.
-/
namespace Talmud.SuspendedOvenTest
open Catalog

def test (v : Person) (below reaches _other : Prop) := v=«rabbi-yehudah-b-ilai» ∧ below ∧ reaches

theorem criterion (b r o : Prop) :
    (((b ∧ r) ∨ o) ∧ ¬test «rabbi-yehudah-b-ilai» b r o) ↔ o ∧ (¬b ∨ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (b r o : Prop) :
    (test «rabbi-yehudah-b-ilai» b True o ∧ ¬test «rabbi-yehudah-b-ilai» b r o ∧ ((b ∧ r) ∨ o)) ↔ b ∧ ¬r ∧ o := by
  simp [test] at * <;> grind

end Talmud.SuspendedOvenTest
