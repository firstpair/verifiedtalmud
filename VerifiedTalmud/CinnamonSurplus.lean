import VerifiedTalmud.Catalog
/-! 5a:27. INFERENCE Rav Yehuda’s split weighing. Compare the same first surplus with an independent second surplus in integral units of a chosen scale. -/
namespace Talmud.CinnamonSurplus
open Catalog

def weighed (p : Person) (scale first second : Nat) :=
  if p = «rav-yehudah-b-yechezkel» then (250*scale+first)+(250*scale+second) else 0

theorem strict (s x y : Nat) :
    500*s+x < weighed «rav-yehudah-b-yechezkel» s x y ↔ 0 < y := by simp [weighed]; omega

theorem ambiguity (s t : Nat) (h : 3 ≤ t) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ x ≠ y ∧ weighed «rav-yehudah-b-yechezkel» s x y = 500*s+t := by
  exact ⟨1,t-1,by omega,by omega,by omega,by simp [weighed]; omega⟩

end Talmud.CinnamonSurplus
