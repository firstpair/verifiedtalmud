import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 54a:9. Rabbi Ami links pleasant study to retention and retention to words prepared on the lips.
MODEL: Read the two links as sufficient directions for this homiletic chain, without empirical claims.
-/
namespace Talmud.StudyRetentionChain
open Catalog

def test (v : Person) (l r p : Prop) := v=«rabbi-ammi» ∧ ((l → r) ∧ (r → p))

theorem criterion (l r p : Prop) (q : test «rabbi-ammi» l r p) :
    (l → p) ∧ (¬p → ¬l ∧ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (l p : Prop) :
    test «rabbi-ammi» l True p ∧ test «rabbi-ammi» l False p ↔ ¬l ∧ p := by
  simp [test] at * <;> grind

end Talmud.StudyRetentionChain
