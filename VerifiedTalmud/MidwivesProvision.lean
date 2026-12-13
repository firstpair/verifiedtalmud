import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 11b:17-18. The baraita distinguishes the midwives’ preservation of life from their additional provision of food and water.
MODEL: The catalog entry denotes the pair collectively. Count children covered by both provisions assuming a common group and one unit of each per child.
-/
namespace Talmud.MidwivesProvision
open Catalog

def test (v : Person) (children water food : Nat) := v=«shifrah-and-puah1» ∧ children≤water ∧ children≤food

theorem criterion (c w f k : Nat) (h : test «shifrah-and-puah1» c w f) :
    test «shifrah-and-puah1» (c+k) w f ↔ k≤min (w-c) (f-c) := by
  simp [test] at * <;> grind

theorem boundary (w f : Nat) :
    test «shifrah-and-puah1» (min w f) w f ∧ ¬test «shifrah-and-puah1» (min w f+1) w f := by
  simp [test] at * <;> grind

end Talmud.MidwivesProvision
