import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 33a:15. Rav Hisda and Rav Huna each observe forty fasts for distinct reasons.
MODEL: Treat fasts as distinct dates for each participant, allowing unknown overlap. No synchrony claimed.
-/
namespace Talmud.PairedFortyFasts
open Catalog

def test (v w : Person) (o d : Nat) := v=«rav-chisda» ∧ w=«rav-huna» ∧ (o≤40 ∧ d+o=80)

theorem criterion (o d : Nat) (q : test «rav-chisda» «rav-huna» o d) :
    40≤d ∧ d≤80 ∧ (d=40 ↔ o=40) := by
  simp [test,«rav-chisda»,«rav-huna»] at * <;> grind

theorem boundary (o d : Nat) (q : test «rav-chisda» «rav-huna» o d) :
    d-o=2*(40-o) := by
  simp [test,«rav-chisda»,«rav-huna»] at * <;> grind

end Talmud.PairedFortyFasts
