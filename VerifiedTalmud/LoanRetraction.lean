import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 99a:10-13. Rav Huna distinguishes first use for retraction. Rabbi Ami’s consecrated loan is taken to imply immediate acquisition.
MODEL: Compare acquisition times only, assuming delivery before use. Exclude accidental loss liability.
-/
namespace Talmud.LoanRetraction
open Catalog

def test (v : Person) (delivery useDay now : Nat) := (if v=«rav-huna» then useDay else delivery)≤now

theorem interval (d u n : Nat) :
    (test «rabbi-ammi» d u n ∧ ¬test «rav-huna» d u n) ↔ d≤n ∧ n<u := by
  simp [test,«rav-huna»,«rabbi-ammi»] at * <;> omega

theorem collapse (d u : Nat) :
    (∀ n, test «rav-huna» d u n ↔ test «rabbi-ammi» d u n) ↔ d=u := by
  constructor
  · intro h; have x:=h d; have y:=h u; simp [test,«rabbi-ammi»,«rav-huna»] at x y; omega
  · intro h n; simp [test,h]

end Talmud.LoanRetraction
