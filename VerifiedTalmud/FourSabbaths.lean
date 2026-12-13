import VerifiedTalmud.Catalog

namespace Talmud.FourSabbaths
open Catalog
set_option autoImplicit false

/- Use day offsets. The first announcement is on a Sabbath.
   Rami's two notices must strictly bracket the announcement series. -/
def series (p : Person) (early start late : Nat) :=
  p = «rami-b-hama» ∧ early < start ∧ ∀ i : Nat, i<4 → start+7*i < late

theorem last (a s b : Nat) :
    series «rami-b-hama» a s b ↔ a<s ∧ s+21<b := by
  constructor
  · intro h; exact ⟨h.2.1,h.2.2 3 (by decide)⟩
  · rintro ⟨h,k⟩; exact ⟨rfl,h,fun i j => by omega⟩

theorem spacing (a b : Nat) :
    (∃ s, series «rami-b-hama» a s b) ↔ 23 ≤ b-a := by
  constructor
  · rintro ⟨s,h⟩
    rw [last] at h
    omega
  · intro h
    exact ⟨a+1,(last ..).mpr (by omega)⟩

end Talmud.FourSabbaths
