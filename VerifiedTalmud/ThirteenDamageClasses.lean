import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:1:3. Ḥiyya’s thirteen categories supplement the four with five injury heads and four custodial roles.
MODEL: Count disjoint headings, treating the four as the core. Explore overlap or missing additions, without adding monetary claims.
-/
namespace Talmud.ThirteenDamageClasses
open Catalog

def test (v : Person) (injury custody overlap : Nat) := v=«rabbi-chiyya» ∧ injury≤5 ∧ custody≤4 ∧ 4+injury+custody=13+overlap

theorem criterion (i c o : Nat) :
    test «rabbi-chiyya» i c o ↔ i=5 ∧ c=4 ∧ o=0 := by
  simp [test] at * <;> grind

theorem boundary (i c o : Nat) (_h : test «rabbi-chiyya» i c o) :
    4+c<i+c ∧ 4+i=i+c := by
  simp [test] at * <;> grind

end Talmud.ThirteenDamageClasses
