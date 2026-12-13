import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 70a:4-6. Rav Huna bar Yehuda fears a perceived flaw when one reader changes scrolls. Three readers using three scrolls pose no such problem.
MODEL: Model one initial scroll per participating reader, counting further scrolls as switches. Set aside the blessings explanation.
-/
namespace Talmud.ReaderSwitch
open Catalog

def test (v : Person) (readers scrolls extras : Nat) := v=«rav-huna-bar-yehuda» ∧ 0<readers ∧ readers+extras=scrolls

theorem threshold (r s e : Nat) (h : test «rav-huna-bar-yehuda» r s e) :
    (e>0 ↔ r<s) ∧ (s=2 → (e>0 ↔ r=1)) := by
  simp [test] at * <;> omega

theorem extendAllocation (r s e k : Nat) (h : test «rav-huna-bar-yehuda» r s e) :
    test «rav-huna-bar-yehuda» (r+k) (s+k) e ∧ (test «rav-huna-bar-yehuda» (r+k) s 0 ↔ k=e) := by
  simp [test] at * <;> omega

end Talmud.ReaderSwitch
