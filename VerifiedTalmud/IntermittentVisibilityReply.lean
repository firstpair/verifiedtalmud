import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 75a:10-11. Rabbi Yose bar Hanina’s forehead case is qualified by Rav Pappa’s intermittent visibility answer.
MODEL: Restrict to a small hairless mark. Compare possibility of visibility with assured prior visibility in two representative states. The case needs prominence without a necessary inference of prior acceptance. This reconstructs an objection only.
-/
namespace Talmud.IntermittentVisibilityReply
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabbi-yose-b-chanina» ∧ w=«rav-pappa» ∧ ((a ∨ b) ∧ ¬(a ∧ b))

theorem criterion (a b : Prop) :
    test «rabbi-yose-b-chanina» «rav-pappa» a b ↔ (a ↔ ¬b) := by
  simp [test,«rabbi-yose-b-chanina»,«rav-pappa»] at * <;> grind

theorem boundary (a b : Prop) (q : test «rabbi-yose-b-chanina» «rav-pappa» a b) :
    test «rabbi-yose-b-chanina» «rav-pappa» b a ∧ ¬test «rabbi-yose-b-chanina» «rav-pappa» a a ∧ ¬test «rabbi-yose-b-chanina» «rav-pappa» b b := by
  simp [test,«rabbi-yose-b-chanina»,«rav-pappa»] at * <;> grind

end Talmud.IntermittentVisibilityReply
