import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 7:5:5. Yoḥanan treats Adam and Zarethan as towns twelve mil apart.
MODEL: Compare proposed readings of a shared intermediate location on the route. No claim about the height of the waters follows from these distances.
-/
namespace Talmud.TownDistanceOverlap
open Catalog

def test (v : Person) (limitA limitZ fromA : Nat) := v=«rabbi-yochanan-b-napacha» ∧ fromA≤12 ∧ fromA≤limitA ∧ 12-fromA≤limitZ

theorem criterion (a b : Nat) :
    (∃ x, test «rabbi-yochanan-b-napacha» a b x) ↔ 12≤a+b := by
  constructor
  · rintro ⟨x,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨12-b,rfl,by omega⟩

theorem boundary (x : Nat) :
    test «rabbi-yochanan-b-napacha» 6 6 x ↔ x=6 := by
  simp [test] at * <;> grind

end Talmud.TownDistanceOverlap
