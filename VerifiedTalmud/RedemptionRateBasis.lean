import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 30b:16. Rav Yosef praises Rav Nahman’s reading that redemption uses the lower valuation whether value rises or falls.
MODEL: Take Rav Nahman as bar Yitzhak following the Hebrew name introducing the exposition at 30b:13, also explicit in the English at 30b:16. Compare integral valuation bases before prorating for remaining years. Equal values coincide.
-/
namespace Talmud.RedemptionRateBasis
open Catalog

def test (v w : Person) (a b x : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«rav-nahman-b-yitzhak» ∧ ((a≤b ∧ x=a ∨ b≤a ∧ x=b))

theorem criterion (a b x y : Nat) (q : test «rav-yosef-b-chiyya» «rav-nahman-b-yitzhak» a b x) :
    (y≤x ↔ y≤a ∧ y≤b) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a b x y k : Nat) (q : test «rav-yosef-b-chiyya» «rav-nahman-b-yitzhak» a b x) (h : test «rav-yosef-b-chiyya» «rav-nahman-b-yitzhak» (a+k) b y) :
    x≤y ∧ y≤x+k ∧ (b≤a → y=x) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.RedemptionRateBasis
