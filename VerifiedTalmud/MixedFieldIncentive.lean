import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 1:2:2. Rabbi Yehuda explains why discarding the plants on roads still rewarded violators through weeding.
MODEL: Value saved weeding and retained plants separately. Compare with loss of the field as a possible counterweight, not a stated market price.
-/
namespace Talmud.MixedFieldIncentive
open Catalog

def test (v : Person) (w p f : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (w+p≤f)

theorem criterion (w p f : Nat) :
    test «rabbi-yehudah-b-ilai» w 0 f ∧ ¬test «rabbi-yehudah-b-ilai» w p f ↔ w≤f ∧ f<w+p := by
  simp [test] at * <;> grind

theorem boundary (w f : Nat) (h : 0<w) :
    ¬test «rabbi-yehudah-b-ilai» w 0 0 ∧ (test «rabbi-yehudah-b-ilai» w 0 f ↔ w≤f) := by
  simp [test] at * <;> grind

end Talmud.MixedFieldIncentive
