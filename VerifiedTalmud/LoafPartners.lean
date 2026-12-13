import VerifiedTalmud.Catalog

namespace Talmud.LoafPartners
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:5:1.
MODELING: Only the joint carrying of a loaf. Model capacities as additive for illustration. When unequal capacities allow exactly one carrier to manage alone the attribution of responsibility is left open. Both single capacities are compared to a positive load. -/

def disputed (p : Option Person) (x y load : Nat) :=
  p=none ∧ x<load ∧ y<load ∧ load≤x+y

theorem range (x y n : Nat) :
    (disputed none x y n ∧ ¬disputed (some «shimon-bar-yochai») x y n) ↔
    max x y<n ∧ n≤x+y := by
  simp [disputed]
  omega

theorem existence (x y : Nat) :
    (∃ n, disputed none x y n ∧ ¬disputed (some «shimon-bar-yochai») x y n) ↔ 0<x ∧ 0<y := by
  simp only [range]
  constructor
  · rintro ⟨n,a,b⟩
    omega
  · intro h
    exact ⟨x+y,by omega⟩

theorem width (x y : Nat) : x+y-max x y = min x y := by
  omega

end Talmud.LoafPartners
