import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:41. Rabbi Jonah questions whether ownership theory explains Rabbi Yohanan’s distinction for excess redemption payments.
MODEL: Let h identify Temple property rather than second tithe, c a claimant and p personal property. Test t validity under the stated claimant explanation. Deliberately vary p independently.
-/
namespace Talmud.RedemptionClaimantTest
open Catalog

def test (v w : Person) (h c _p t : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yonah» ∧ ((h ↔ c) ∧ (c ↔ t))

theorem criterion (h c p t : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-yonah» h c p t) :
    test «rabbi-yochanan-b-napacha» «rabbi-yonah» h c (¬p) t ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yonah» (¬h) c p t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yonah»] at * <;> grind

theorem boundary (h p t : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yonah» h True p t ∨ test «rabbi-yochanan-b-napacha» «rabbi-yonah» h False p t) ↔ (h ↔ t) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yonah»] at * <;> grind

end Talmud.RedemptionClaimantTest
