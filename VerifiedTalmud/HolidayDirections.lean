import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 39a:8. Judah proposes separate directions or ordinary town status on one of two uncertain festival days.
MODEL: Restrict to the three distinct choices east, west and town. Use the listed changes in either order, excluding unchanged assignments from the comparison.
-/
namespace Talmud.HolidayDirections
open Catalog

def change (v : Person) (a b : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ a<3 ∧ b<3 ∧ a≠b

theorem completion (a b : Nat) (k : change «rabbi-yehudah-b-ilai» a b) :
    ∃ c, change «rabbi-yehudah-b-ilai» b c ∧ change «rabbi-yehudah-b-ilai» c a ∧ a+b+c=3 := by
  unfold change at *; exact ⟨3-a-b,⟨rfl,by omega,by omega,by omega⟩,⟨rfl,by omega,by omega,by omega⟩,by omega⟩

theorem swap (a b : Nat) :
    change «rabbi-yehudah-b-ilai» a b ↔ change «rabbi-yehudah-b-ilai» b a := by
  simp [change]; omega

end Talmud.HolidayDirections
