import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 95b:13. Rav counts ten survivors while Shmuel counts nine.
MODEL: Compare the two reports against a common partial tally with an unspecified residual. No harmonization of the two totals is assumed.
-/
namespace Talmud.RemnantReports
open Catalog

def test (v : Person) (counted missing : Nat) := v=«rav» ∧ counted+missing=10 ∨ v=«shmuel-(amora)» ∧ counted+missing=9

theorem criterion (c a b : Nat) (h : test «rav» c a) (k : test «shmuel-(amora)» c b) :
    a=b+1 ∧ c≤9 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c : Nat) :
    test «rav» c 0 ∧ ¬(∃ m, test «shmuel-(amora)» c m) ↔ c=10 := by
  simp [test,«rav»,«shmuel-(amora)»] <;> grind

end Talmud.RemnantReports
