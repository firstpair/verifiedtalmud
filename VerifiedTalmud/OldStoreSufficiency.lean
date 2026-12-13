import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 91b:13-15. Naḥman’s supporting teaching denies exhaustion of old grain and Sheshet’s denies deterioration before the new crop.
MODEL: Measure time until exhaustion and time until loss of quality. Use a half-open waiting interval ending at harvest.
-/
namespace Talmud.OldStoreSufficiency
open Catalog

def test (v : Person) (supply quality harvest : Nat) := v=«rav-nachman-b-yaakov» ∧ harvest≤supply ∨ v=«rav-sheshet» ∧ harvest≤quality

theorem criterion (s q h : Nat) :
    test «rav-nachman-b-yaakov» s q h ∧ test «rav-sheshet» s q h ↔ h≤min s q := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem boundary (s q h : Nat) :
    test «rav-nachman-b-yaakov» s q h ∧ ¬test «rav-sheshet» s q h ↔ q<h ∧ h≤s := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.OldStoreSufficiency
