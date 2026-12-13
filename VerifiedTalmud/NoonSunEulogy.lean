import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 25b:10. The eulogy compares Rabbi Yohanan’s death to the image he identified with Josiah’s day.
MODEL: Treat the first comparison as equality in hardship, not equality of dates. Use a function assigning hardship to days. The interpretation identifies the day of the noon-sunset image with Josiah’s.
-/
namespace Talmud.NoonSunEulogy
open Catalog

def test (v w : Person) (rank : Nat → Nat) (y i j : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«josiah» ∧ rank y=rank i ∧ i=j

theorem criterion (rank : Nat → Nat) (y j : Nat) :
    (∃ i, test «rabbi-yochanan-b-napacha» «josiah» rank y i j) ↔ rank y=rank j := by
  constructor
  · rintro ⟨i,_,_,h,rfl⟩
    exact h
  · exact fun h => ⟨j,rfl,rfl,h,rfl⟩

theorem boundary (y j : Nat) (h : y≠j) :
    ∃ rank, test «rabbi-yochanan-b-napacha» «josiah» rank y j j ∧ y≠j := by
  exact ⟨fun _ => 1,⟨rfl,rfl,rfl,rfl⟩,h⟩

end Talmud.NoonSunEulogy
