import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 105a:11-13. Rabbi Yonatan’s cited teaching explains why an oath-bound judgment cannot be rescinded.
MODEL: Compare actual cancellation c with possibility p and an accompanying oath o. Use the stated two-case explanation of possibility. Do not assume a cancellable decree is canceled.
-/
namespace Talmud.OathSealedJudgment
open Catalog

def test (v : Person) (o p c : Prop) := v=«rabbi-yonatan» ∧ ((o → ¬p) ∧ (¬o → p) ∧ (c → p))

theorem criterion (o p : Prop) :
    test «rabbi-yonatan» o p True ↔ ¬o ∧ p := by
  simp [test] at * <;> grind

theorem boundary (o c : Prop) :
    test «rabbi-yonatan» o True c ∧ test «rabbi-yonatan» o True (¬c) ↔ ¬o := by
  simp [test] at * <;> grind

end Talmud.OathSealedJudgment
