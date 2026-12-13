import VerifiedTalmud.Catalog

namespace Talmud.HiddenHouses
open Catalog
set_option autoImplicit false

/- Only a pair of necessary temporal conditions, no prediction.
   Times are the first stages at which each house is already absent. -/
def consistent (a b : Person) (east west arrival : Nat) :=
  a = «yehudah-b-hiyya» ∧ b = «hizkiyah-b-hiyya» ∧ east ≤ arrival ∧ west ≤ arrival

theorem boundary (x y t : Nat) :
    consistent «yehudah-b-hiyya» «hizkiyah-b-hiyya» x y t ↔ max x y ≤ t := by
  simp [consistent]
  omega

theorem invisible_change (x y k : Nat) :
    (∀ t, consistent «yehudah-b-hiyya» «hizkiyah-b-hiyya» x y t ↔
          consistent «yehudah-b-hiyya» «hizkiyah-b-hiyya» (x+k) y t)
    ↔ k = 0 ∨ x+k ≤ y := by
  constructor
  · intro h
    have r := (h (max x y)).mp ((boundary x y _).mpr (Nat.le_refl _))
    have := r.2.2.1
    omega
  · intro h t
    simp [consistent]
    omega

theorem no_fixed_date (x y limit : Nat) :
    ∃ t, t > limit ∧ consistent «yehudah-b-hiyya» «hizkiyah-b-hiyya» x y t :=
  ⟨x+y+limit+1,by omega,rfl,rfl,by omega⟩

end Talmud.HiddenHouses
