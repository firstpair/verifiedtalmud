import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 82a:13. The remedy for the shared wall requires rebuilding four cubits inside one’s own land.
MODEL: Let x be distance to the old boundary and y to the replacement along a common inward coordinate. Model the prescribed four-cubit retreat exactly.
-/
namespace Talmud.RebuiltWallSetback
open Catalog

def test (x y : Nat) := x=y+4

theorem criterion (x : Nat) :
    (∃ y, test x y) ↔ 4≤x := by
  constructor
  · rintro ⟨y,h⟩
    unfold test at h
    omega
  · exact fun h => ⟨x-4,by unfold test <;> omega⟩

theorem boundary (x y a b : Nat) (h : test x y) (q : test a b) :
    (x≤a ↔ y≤b) ∧ a-x=b-y := by
  simp [test] at * <;> omega

end Talmud.RebuiltWallSetback
