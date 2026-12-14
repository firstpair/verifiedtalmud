import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 9b:6. Rabbi Shimon bar Yohai transfers personal impurity from confirmed status to counting days through the shared laundering language.
MODEL: Treat the analogy as one-way and conditional on both textual anchors. A failed transfer need not invalidate either stage separately.
-/
namespace Talmud.CountingDaysAnalogy
open Catalog

def test (v : Person) (a b c d : Prop) := v=«shimon-bar-yochai» ∧ ((a ∧ b ∧ c → d))

theorem criterion (a b c d : Prop) (h : test «shimon-bar-yochai» a b c d) (q : c) (k : ¬d) :
    ¬a ∨ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) :
    ¬test «shimon-bar-yochai» a b c d ↔ test «shimon-bar-yochai» a b c (¬d) ∧ a ∧ b ∧ c ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.CountingDaysAnalogy
