import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 7:7:4. Rabbi Yannai as reported by Rabbi Yohanan limits collection from minors’ assets to accruing interest while Rabbi Nathan adds claims.
MODEL: Compare the listed grounds alone, without assigning a rate or priority of land. Combine the two additions attributed to Nathan.
-/
namespace Talmud.MinorEstateExceptions
open Catalog

def test (v : Person) (i k r d : Prop) := (v=«rabbi-yannai» ∧ i) ∨ (v=«rabbi-natan-habavli» ∧ (i ∨ k ∨ r ∨ d))

theorem criterion (i k r d : Prop) :
    test «rabbi-natan-habavli» i k r d ∧ ¬test «rabbi-yannai» i k r d ↔ ¬i ∧ (k ∨ r ∨ d) := by
  simp [test,«rabbi-yannai»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (i k r d : Prop) (h : test «rabbi-natan-habavli» i k r d) :
    ¬test «rabbi-natan-habavli» i False r d ↔ k ∧ ¬i ∧ ¬r ∧ ¬d := by
  simp [test,«rabbi-yannai»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.MinorEstateExceptions
