import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 93b:12-14. Rav Pappa assigns different disciplinary consequences to the two quantities.
MODEL: Compare the final barley and olive thresholds for a single location. Assume a positive smaller barley standard.
-/
namespace Talmud.ButcherThresholdRoles
open Catalog

def test (v : Person) (b o x : Nat) := v=«rav-pappa» ∧ (0<b ∧ b<o ∧ b≤x ∧ x<o)

theorem criterion (b o x k : Nat) (q : test «rav-pappa» b o x) :
    ¬test «rav-pappa» b o (x+k) ↔ o-x≤k := by
  simp [test] at * <;> grind

theorem boundary (b o x : Nat) (q : test «rav-pappa» b o x) :
    ¬test «rav-pappa» b o (x+1) ∧ ¬test «rav-pappa» b o (x-1) ↔ o=b+1 := by
  simp [test] at * <;> grind

end Talmud.ButcherThresholdRoles
