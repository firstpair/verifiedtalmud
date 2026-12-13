import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 13a:12-16. The Gemara puts Rabbi Eliezer’s practical alternatives before his fallback response.
MODEL: Represent two available alternatives and reserve the fallback for the residual case.
-/
namespace Talmud.ReplySequence
open Catalog

def test (v : Person) (first second : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ¬(first ∨ second)

theorem removal (a b : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» False b ∧ ¬test «rabbi-eliezer-b-hyrcanus» a b) ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem pooled (a b c d : Prop) :
    test «rabbi-eliezer-b-hyrcanus» (a ∨ c) (b ∨ d) ↔ test «rabbi-eliezer-b-hyrcanus» a b ∧ test «rabbi-eliezer-b-hyrcanus» c d := by
  simp [test] at * <;> grind

end Talmud.ReplySequence
