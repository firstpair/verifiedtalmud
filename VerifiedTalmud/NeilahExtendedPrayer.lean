import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:1:23-24. Rav Mattana explains how Rav’s early start could reach the closing of the heavenly gates.
MODEL: Use an earlier start s and a later target t. Reaching the time means the prayer continues at least until it. No clock value or exact endpoint is inferred.
-/
namespace Talmud.NeilahExtendedPrayer
open Catalog

def test (v w : Person) (s t d : Nat) := v=«rav» ∧ w=«rav-matenah» ∧ (s<t ∧ t≤s+d)

theorem criterion (s t d : Nat) (h : test «rav» «rav-matenah» s t d) :
    0<t-s ∧ t-s≤d ∧ ¬test «rav» «rav-matenah» s t 0 := by
  simp [test,«rav»,«rav-matenah»] at * <;> grind

theorem boundary (s t d k : Nat) (h : test «rav» «rav-matenah» s t d) :
    test «rav» «rav-matenah» s t (d-k) ↔ k≤s+d-t := by
  simp [test,«rav»,«rav-matenah»] at * <;> omega

end Talmud.NeilahExtendedPrayer
