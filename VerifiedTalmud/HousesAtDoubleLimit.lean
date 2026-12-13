import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 51b:10. Rav Huna sets the two houses two Sabbath limits apart.
MODEL: Model a straight path with origin at the first house and a candidate residence on the path. Use a common positive limit and measure both distances independently of how residence is established.
-/
namespace Talmud.HousesAtDoubleLimit
open Catalog

def test (v : Person) (l x p : Nat) := v=«rav-huna» ∧ (0<l ∧ x≤2*l ∧ x≤p ∧ 2*l-x≤p)

theorem criterion (l x : Nat) (h : 0<l) :
    test «rav-huna» l x l ↔ x=l := by
  simp [test] at * <;> grind

theorem boundary (l x p : Nat) (h : test «rav-huna» l x p) :
    l≤p ∧ x-l+l≤p ∧ l-x+l≤p := by
  simp [test] at * <;> grind

end Talmud.HousesAtDoubleLimit
