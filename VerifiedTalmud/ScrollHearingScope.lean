import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:5:2. Rav Mattana’s attribution to Rabbi Yose is used against restricting the dispute to Shema.
MODEL: Assume the cited exclusion is operative and rests on the hearing reason. Treat the possible textual omission as a separate condition. Infer scope only under that reading.
-/
namespace Talmud.ScrollHearingScope
open Catalog

def test (v w : Person) (e a s : Prop) := v=«rav-matenah» ∧ w=«rabbi-yose-b-chalafta» ∧ ((e ∧ a → s))

theorem criterion (e a s : Prop) :
    (test «rav-matenah» «rabbi-yose-b-chalafta» e a s ∧ ¬test «rav-matenah» «rabbi-yose-b-chalafta» e a False) ↔ e ∧ a ∧ s := by
  simp [test,«rav-matenah»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (e a s : Prop) (h : test «rav-matenah» «rabbi-yose-b-chalafta» e a s) (q : ¬s) :
    (a → ¬e) ∧ (e → ¬a) ∧ ¬test «rav-matenah» «rabbi-yose-b-chalafta» True True s := by
  simp [test,«rav-matenah»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ScrollHearingScope
