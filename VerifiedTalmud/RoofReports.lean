import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:8:4. Aeneas bar Pazi reports carrying even over one or two kor. Meir limits to two bet seah. The subsequent Rav and Samuel contrast is kept separate.
MODEL: Compare the cases up to two kor only, assuming thirty seah per kor and monotonicity within the permitted range.
-/
namespace Talmud.RoofReports
open Catalog

def covered (report : Person) (a : Nat) :=
  (report = «rebbi-aeneas-b-pazi» ∧ a ≤ 2*30) ∨ (report = «rabbi-meir» ∧ a ≤ 2)

theorem interval (a : Nat) :
    (covered «rebbi-aeneas-b-pazi» a ∧ ¬ covered «rabbi-meir» a) ↔ 3 ≤ a ∧ a ≤ 60 := by
  simp [covered, «rebbi-aeneas-b-pazi», «rabbi-meir»]
  omega

theorem splitRoof (a : Nat) :
    (∃ x y, x+y = a ∧ covered «rabbi-meir» x ∧ covered «rabbi-meir» y) ↔ a ≤ 4 := by
  simp [covered, «rebbi-aeneas-b-pazi», «rabbi-meir»]
  constructor
  · rintro ⟨x,y,h⟩
    omega
  · exact fun h => ⟨min a 2,a-2,by omega⟩

theorem neitherSmall (a : Nat) (h : a = 30 ∨ a = 60) :
    covered «rebbi-aeneas-b-pazi» a ∧ ¬ ∃ x y, x+y = a ∧ covered «rabbi-meir» x ∧ covered «rabbi-meir» y := by
  rw [splitRoof]
  simp [covered]
  omega

end Talmud.RoofReports
