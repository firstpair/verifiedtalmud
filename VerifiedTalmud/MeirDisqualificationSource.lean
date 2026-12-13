import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:2:3. The revised explanation of Rabbi Meir distinguishes a change due to misconduct from a status already lost through marriage.
MODEL: Compare that distinction with the original suggested inability to return. Let r indicate eligibility to return, m prior loss through marriage, and d a change due to the act. Test the proposed conditions only.
-/
namespace Talmud.MeirDisqualificationSource
open Catalog

def test (v : Person) (u r m d : Prop) := v=«rabbi-meir» ∧ ((u ∧ d ∧ ¬m) ∨ (¬u ∧ ¬r))

theorem criterion (r m d : Prop) :
    test «rabbi-meir» False r m d ∧ ¬test «rabbi-meir» True r m d ↔ ¬r ∧ (m ∨ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (r m : Prop) :
    test «rabbi-meir» True r m True ∧ ¬test «rabbi-meir» False r m True ↔ r ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.MeirDisqualificationSource
