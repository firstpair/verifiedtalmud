import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 21b:6-7. Rabbi Yehoshua ben Levi distinguishes Sabbath from Festival and Rav Aha bar Yaakov invokes cup remnants even on Sabbath.
MODEL: Test the two preventive grounds in isolation. Assume extra preparation risk on festivals and vary whether the cup residue concern arises, without ruling on new invitations.
-/
namespace Talmud.InvitationsCupRemnants
open Catalog

def test (v : Person) (f r : Prop) := ¬f ∧ (v=«rabbi-yehoshua-b-levi» ∨ v=«rav-aha-b-yaakov» ∧ ¬r)

theorem criterion (f r : Prop) :
    test «rabbi-yehoshua-b-levi» f r ∧ ¬test «rav-aha-b-yaakov» f r ↔ ¬f ∧ r := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav-aha-b-yaakov»] at * <;> grind

theorem boundary (f r : Prop) :
    ¬(test «rav-aha-b-yaakov» f r ↔ test «rav-aha-b-yaakov» (¬f) r) ↔ ¬r := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav-aha-b-yaakov»] at * <;> grind

end Talmud.InvitationsCupRemnants
