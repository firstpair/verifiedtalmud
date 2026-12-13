import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:7:9. Rabbi Yoḥanan proposes majority presumptions for found offerings and the passage objects that well-being offerings include both sexes.
MODEL: Test only the proposed male majority and the instability of the inference under reclassification, without treating sex as proof of offering type.
-/
namespace Talmud.FoundAnimalMajorities
open Catalog

def test (v : Person) (m f : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (f<m)

theorem criterion (m f k : Nat) (_h : test «rabbi-yochanan-b-napacha» m f) (kq : k≤m) :
    test «rabbi-yochanan-b-napacha» (m-k) (f+k) ↔ 2*k<m-f := by
  simp [test] at * <;> grind

theorem boundary (m f k : Nat) (_h : test «rabbi-yochanan-b-napacha» m f) :
    ¬test «rabbi-yochanan-b-napacha» m (f+k) ↔ m-f≤k := by
  simp [test] at * <;> grind

end Talmud.FoundAnimalMajorities
