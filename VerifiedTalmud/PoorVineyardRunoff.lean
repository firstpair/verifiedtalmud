import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 110b:6. Ben Sira juxtaposes a low roof receiving runoff with a high vineyard losing soil.
MODEL: Take integer elevations for the affected roof and vineyard against their respective neighbors, modeling the direction of descent alone.
-/
namespace Talmud.PoorVineyardRunoff
open Catalog

def test (v : Person) (r n u z : Nat) := v=«ben-sira» ∧ (r<n ∧ z<u)

theorem criterion (r n u z : Nat) (q : test «ben-sira» r n u z) :
    n≤z → r+2≤u := by
  simp [test] at * <;> grind

theorem boundary (r n u z d : Nat) (q : test «ben-sira» r n u z) :
    test «ben-sira» (r+d) n u (z+d) ↔ d<min (n-r) (u-z) := by
  simp [test] at * <;> grind

end Talmud.PoorVineyardRunoff
