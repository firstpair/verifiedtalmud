import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 47b:10-11. Rav Huna accepts the conflicting groups separately and Rav Ḥisda excludes them. Distinct parties separate the disputes.
MODEL: Use independent notes with entirely distinct parties. Compare the combined supported amount to the smaller single-party recovery. No inference about joint testimony.
-/
namespace Talmud.SeparateDebtors
open Catalog

def test (v : Person) (a b : Nat) := if v=«rav-huna» then a+b else 0

theorem position (a b : Nat) :
    test «rav-chisda» a b<min a b ∧ min a b<test «rav-huna» a b ↔ 0<a ∧ 0<b := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

theorem gap (a b : Nat) :
    test «rav-huna» a b-min a b=max a b ∧ (test «rav-chisda» a b=min a b ↔ a=0 ∨ b=0) := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

end Talmud.SeparateDebtors
