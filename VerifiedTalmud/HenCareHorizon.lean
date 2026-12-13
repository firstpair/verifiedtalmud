import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 28b:15-17. Naḥman bar Yitzḥak groups a productive hen with large working livestock under the twelve-month rule transmitted by Naḥman from Shmuel.
MODEL: Measure months from finding each animal. Use a half-open interval and compare only the productive cases.
-/
namespace Talmud.HenCareHorizon
open Catalog

def tending (v : Person) (start now : Nat) :=
  (v=«rav-nahman-b-yitzhak» ∨ v=«shmuel-(amora)») ∧ start≤now ∧ now<start+12

theorem overlap (a b : Nat) :
    (∃ t, tending «rav-nahman-b-yitzhak» a t ∧ tending «shmuel-(amora)» b t) ↔ max a b-min a b<12 := by
  constructor
  · rintro ⟨t,h,k⟩; unfold tending at *; omega
  · intro h; exact ⟨max a b,by simp [tending]; omega⟩

theorem last (a t : Nat) :
    tending «rav-nahman-b-yitzhak» a t ∧ ¬tending «rav-nahman-b-yitzhak» a (t+1) ↔ t=a+11 := by
  simp [tending]; omega

end Talmud.HenCareHorizon
