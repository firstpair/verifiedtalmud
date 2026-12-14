import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 29b:9-10. Rabbi Simai and Rabbi Yeshevav give competing accounts of Rabbi Akiva’s classification.
MODEL: Use the English explanation that the broader profile reaches the High Priest’s widow case. Restrict comparison to the prohibited unions under discussion. W denotes the exception and M the disputed offspring classification.
-/
namespace Talmud.WidowExceptionProfiles
open Catalog

def test (v : Person) (x m : Prop) := v=«rebbi-simai» ∧ (m ↔ ¬x) ∨ v=«rabbi-yeshevav» ∧ m

theorem criterion (x m : Prop) :
    test «rebbi-simai» x m ∧ test «rabbi-yeshevav» x m ↔ ¬x ∧ m := by
  simp [test,«rebbi-simai»,«rabbi-yeshevav»] at * <;> grind

theorem boundary (x m : Prop) (h : test «rebbi-simai» x m) :
    test «rabbi-yeshevav» x (¬m) ↔ x := by
  simp [test,«rebbi-simai»,«rabbi-yeshevav»] at * <;> grind

end Talmud.WidowExceptionProfiles
