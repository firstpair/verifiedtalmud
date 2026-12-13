import VerifiedTalmud.Catalog
import VerifiedTalmud.Nazir

/-!
SOURCE: Jerusalem Talmud Nazir 3:2:2. All offerings under Yohanan's reported position and one under Shimon. Compare Pappeyas's timing in 3:2:1 only as a separate constraint.
MODEL: Fix shaving as completed, a positive total and no question about allocation.
-/
namespace Talmud.OfferingCompletion
open Catalog

open Nazir

def enough (v : Person) (made total : Nat) :=
  if v = «shimon-bar-yochai» then 1 ≤ made else total ≤ made

theorem partialBand (n k : Nat) :
    (enough «shimon-bar-yochai» k n ∧ ¬ enough «rabbi-yochanan-b-napacha» k n) ↔
      0 < k ∧ k < n := by
  simp [enough, «shimon-bar-yochai», «rabbi-yochanan-b-napacha»]
  omega

theorem timingAlone (s a n : Nat) (h : testimony «rabbi-pappeyas» s a) (hn : 1 < n) :
    ∃ m, sufficient .partialDay 1 m ∧ sufficient .partialDay m a ∧
      enough «shimon-bar-yochai» 1 n ∧ ¬ enough «rabbi-yochanan-b-napacha» 1 n := by
  rw [h.2.2]
  exact ⟨30, (by simp [sufficient,target,credit]), (by simp [sufficient,target,credit]), (partialBand n 1).mpr ⟨by decide,hn⟩⟩

theorem jointBoundary (s a n k m : Nat) (h : testimony «rabbi-pappeyas» s a)
    (c : Count) :
    (sufficient c 1 m ∧ sufficient c m a ∧ enough «shimon-bar-yochai» k n ∧
      ¬ enough «rabbi-yochanan-b-napacha» k n) ↔
       m = 30 ∧ c ≠ .full ∧ 0 < k ∧ k < n := by
  rw [h.2.2,partialBand]
  have t := day59_forces_day30 c m
  grind

end Talmud.OfferingCompletion
