import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 38a:10-11. Rav Nahman bar Yitzhak argues that a later finding need not establish a terminal sign.
MODEL: Model evidence as an interval of possible times from the start through the end. Contrast admitting earlier signs with requiring the final instant, without resolving subsequent objections.
-/
namespace Talmud.NightEvidenceTiming
open Catalog

def test (v : Person) (l u e : Nat) := v=«rav-nahman-b-yitzhak» ∧ (l≤u ∧ u≤e)

theorem criterion  (l u e : Nat) (h : test «rav-nahman-b-yitzhak» l u e) :
    (∀ t, l≤t → t≤u → t=e) ↔ l=e := by
  constructor
  · intro q
    exact q l (Nat.le_refl _) h.2.1
  · simp [test] at * <;> grind

theorem boundary (l u e : Nat) (h : test «rav-nahman-b-yitzhak» l u e) :
    (l≤e ∧ e≤u) ∧ l<e ↔ u=e ∧ l<u := by
  simp [test] at * <;> grind

end Talmud.NightEvidenceTiming
