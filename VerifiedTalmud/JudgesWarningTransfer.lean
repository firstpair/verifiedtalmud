import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:8:2. Rabbi Yishmael reads the direct warning as addressing judges and the discussion infers an extension to substitute names.
MODEL: Let j state a warning on judges and n one on substitute names. Compare acceptance of the proposed inference r with leaving the second warning independent. No sanction is deduced.
-/
namespace Talmud.JudgesWarningTransfer
open Catalog

def test (v : Person) (r j n : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (j ∧ (r → j → n))

theorem criterion (j n : Prop) :
    test «rabbi-yishmael-b-elisha» False j n ∧ ¬test «rabbi-yishmael-b-elisha» True j n ↔ j ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (r j : Prop) :
    (test «rabbi-yishmael-b-elisha» r j True ∧ test «rabbi-yishmael-b-elisha» r j False) ↔ j ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.JudgesWarningTransfer
