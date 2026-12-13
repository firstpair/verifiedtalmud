import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:6:10. Samuel bar Isaac speaks of care three times. Zeira qualifies the assurance against deliberate return.
MODEL: Compare the bare threshold with the qualified reading, recording a subsequent relapse separately.
-/
namespace Talmud.ThreefoldGuard
open Catalog

def test (v : Person) (care : Nat) (returning : Prop) := 3≤care ∧ (v=«rabbi-shmuel-b-yitzhak» ∨ v=«rav-zera» ∧ ¬returning)

theorem criterion (n : Nat) (r : Prop) :
    test «rabbi-shmuel-b-yitzhak» n r ∧ ¬test «rav-zera» n r ↔ 3≤n ∧ r := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-zera»] at * <;> grind

theorem boundary (n : Nat) (r : Prop) :
    test «rav-zera» (n+1) r ∧ ¬test «rav-zera» n r ↔ n=2 ∧ ¬r := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-zera»] at * <;> grind

end Talmud.ThreefoldGuard
