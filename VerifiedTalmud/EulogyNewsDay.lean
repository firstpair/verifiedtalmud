import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:5-6. Rav Pappa’s festival exception for a scholar is reconciled by Rav Pappi with a eulogy away from the bier.
MODEL: For the intermediate days let physical presence or the day news arrives satisfy the presence condition. Count days from hearing, not death.
-/
namespace Talmud.EulogyNewsDay
open Catalog

def test (v w : Person) (s p : Prop) (d : Nat) := v=«rav-pappa» ∧ w=«rav-pappi» ∧ (s ∧ (p ∨ d=0))

theorem criterion (s p : Prop) (d : Nat) :
    (test «rav-pappa» «rav-pappi» s p d ∧ ¬test «rav-pappa» «rav-pappi» s p (d+1)) ↔ s ∧ ¬p ∧ d=0 := by
  simp [test,«rav-pappa»,«rav-pappi»] at * <;> grind

theorem boundary (s p : Prop) (d : Nat) (h : test «rav-pappa» «rav-pappi» s p d) :
    (test «rav-pappa» «rav-pappi» s p (d+1) ↔ p) ∧ (¬p → s ∧ d=0) := by
  simp [test,«rav-pappa»,«rav-pappi»] at * <;> grind

end Talmud.EulogyNewsDay
