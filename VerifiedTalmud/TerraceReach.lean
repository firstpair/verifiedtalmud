import VerifiedTalmud.Catalog

namespace Talmud.TerraceReach
open Catalog
set_option autoImplicit false

def appearance (reporter : Person) (ticks unit : Nat) :=
  reporter = «rabbi-shmuel-b-nahmani» ∧ ticks < unit

theorem between (h u : Nat) :
    appearance «rabbi-shmuel-b-nahmani» h u ∧ h ≠ 0 ↔ 1 ≤ h ∧ h < u := by
  simp [appearance]
  omega

theorem resolution (u : Nat) :
    (∃ h, appearance «rabbi-shmuel-b-nahmani» h u ∧ h ≠ 0) ↔ 2 ≤ u := by
  simp only [between]
  constructor
  · rintro ⟨h,a,b⟩
    omega
  · exact fun a => ⟨1, Nat.le_refl _,a⟩

end Talmud.TerraceReach
