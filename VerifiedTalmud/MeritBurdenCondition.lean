import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:5. Rav Yitzhak son of Rav Yehuda explains the appeal to avoid illness by the subsequent burden of presenting merit.
MODEL: Treat the image as a conditional argument only. Let i mean illness, e exemption and m merit adduced. A demand of proof is necessary in the stated case, not a promise of recovery.
-/
namespace Talmud.MeritBurdenCondition
open Catalog

def test (v : Person) (i e m : Prop) := v=«rav-yitzhak-b-rav-yehudah» ∧ ((i ∧ e → m))

theorem criterion (i e : Prop) :
    test «rav-yitzhak-b-rav-yehudah» i e True ∧ ¬test «rav-yitzhak-b-rav-yehudah» i e False ↔ i ∧ e := by
  simp [test] at * <;> grind

theorem boundary (i m : Prop) :
    test «rav-yitzhak-b-rav-yehudah» i False m ∧ test «rav-yitzhak-b-rav-yehudah» i True m ↔ ¬i ∨ m := by
  simp [test] at * <;> grind

end Talmud.MeritBurdenCondition
