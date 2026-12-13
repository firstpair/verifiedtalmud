import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:8-9. The case of Shmuel HaKatan is reconciled with the concern for reversal ascribed to Rava.
MODEL: Hold confusion during the disputed blessing fixed. Compare suspicion alone with the restriction that removal requires failure to begin. Do not choose between alternate transmitters of the restriction.
-/
namespace Talmud.StartedBlessingRemoval
open Catalog

def test (v w : Person) (r c b : Prop) := v=«rava» ∧ w=«shmuel-the-little» ∧ (c ∧ (r → ¬b))

theorem criterion (c b : Prop) :
    test «rava» «shmuel-the-little» False c b ∧ ¬test «rava» «shmuel-the-little» True c b ↔ c ∧ b := by
  simp [test,«rava»,«shmuel-the-little»] at * <;> grind

theorem boundary (r c : Prop) :
    (test «rava» «shmuel-the-little» r c False ↔ test «rava» «shmuel-the-little» r c True) ↔ ¬c ∨ ¬r := by
  simp [test,«rava»,«shmuel-the-little»] at * <;> grind

end Talmud.StartedBlessingRemoval
