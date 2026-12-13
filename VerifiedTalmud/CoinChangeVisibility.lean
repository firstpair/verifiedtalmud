import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 97a:12-15. Rav Huna distinguishes intrinsic change and Rav Yehuda distinguishes visible impairment.
MODEL: Compare the objections on the two proposed grounds for requiring original value, restricted to the cited analogies.
-/
namespace Talmud.CoinChangeVisibility
open Catalog

def test (v : Person) (c e : Prop) := v=«rav-huna» ∧ c ∨ v=«rav-yehudah-b-yechezkel» ∧ e

theorem criterion (c e : Prop) :
    test «rav-yehudah-b-yechezkel» c e ∧ ¬test «rav-huna» c e ↔ ¬c ∧ e := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (c e : Prop) (q : c → e) :
    (test «rav-huna» c e ↔ test «rav-yehudah-b-yechezkel» c e) ↔ (¬c → ¬e) := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.CoinChangeVisibility
