import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:1:20. The discussion considers two perutot or two silver maot by combining plurality and coin denomination.
MODEL: Let the smallest silver coin be worth m perutot. Compare a doubled base with a doubled silver denomination.
-/
namespace Talmud.SilverPairDerivation
open Catalog

def test (m x : Nat) := 2≤x ∧ x<2*m

theorem criterion (m x : Nat) (_q : 1≤m) :
    test m x ↔ 1≤x/2 ∧ x/2<m := by
  simp [test] at * <;> omega

theorem boundary (m : Nat) :
    (∃ x, test m x) ↔ 1<m := by
  constructor
  · rintro ⟨x,q⟩
    unfold test at q
    omega
  · intro q
    exact ⟨2,by unfold test <;> omega⟩

end Talmud.SilverPairDerivation
