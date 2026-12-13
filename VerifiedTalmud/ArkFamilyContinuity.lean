import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 108b:18. Rabbi Yohanan distinguishes families emerging from the ark from the very individuals entering it.
MODEL: For a single represented family with some original members missing, separate surviving entrants from descendants. The illustration assumes no other entrants.
-/
namespace Talmud.ArkFamilyContinuity
open Catalog

def test (v : Person) (i s d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (s<i ∧ 0<s+d)

theorem criterion (i s d : Nat) (h : test «rabbi-yochanan-b-napacha» i s d) :
    (s+d=i ↔ d=i-s) ∧ (i≤s+d → 0<d) := by
  simp [test] at * <;> grind

theorem boundary (i d : Nat) :
    test «rabbi-yochanan-b-napacha» i 0 d ↔ i>0 ∧ d>0 := by
  simp [test] at * <;> grind

end Talmud.ArkFamilyContinuity
