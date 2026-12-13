import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 46a:9-11. Rav and Shmuel read separate offers. Rabbi Ami reads one collective offer with earlier fruit consumed as a loan.
MODEL: Use hundredths of a peruta for the most valuable earlier date and the last date. Compare interpretations of distinct clauses.
-/
namespace Talmud.LastDateValue
open Catalog

def test (v : Person) (prior last : Nat) := 100≤last ∨ (v=«rav» ∧ 100≤prior)

theorem split (a b : Nat) :
    (test «rav» a b ∧ ¬test «rabbi-ammi» a b) ↔ 100≤a ∧ b<100 := by
  simp [test,«rav»,«rabbi-ammi»] at * <;> omega

theorem swap (a b : Nat) (h : test «rav» a b) :
    (test «rabbi-ammi» a b ↔ test «rabbi-ammi» b a) ↔ 100≤min a b := by
  simp [test,«rav»,«rabbi-ammi»] at * <;> omega

end Talmud.LastDateValue
