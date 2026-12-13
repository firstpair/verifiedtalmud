import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:5:2. Rabbi Yohanan’s two questions test the general classifications of benefit for manumission and divorce against the Mishnah including Rabbi Meir’s account.
MODEL: For absent recipients compare actual benefit flags s and d with two blanket classifications. The flag r selects the Sages’ rule rather than Rabbi Meir’s. This tests those predictions only, without ruling on acquisition.
-/
namespace Talmud.AbsentRecipientCountercases
open Catalog

def test (v w : Person) (s d r : Prop) := v=«rabbi-meir» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((s ↔ r) ∧ ¬d)

theorem criterion (s d : Prop) :
    ¬test «rabbi-meir» «rabbi-yochanan-b-napacha» s d True ∧ ¬test «rabbi-meir» «rabbi-yochanan-b-napacha» s d False ↔ d := by
  simp [test,«rabbi-meir»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s d : Prop) :
    test «rabbi-meir» «rabbi-yochanan-b-napacha» s d False ∧ ¬test «rabbi-meir» «rabbi-yochanan-b-napacha» s d True ↔ ¬s ∧ ¬d := by
  simp [test,«rabbi-meir»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AbsentRecipientCountercases
