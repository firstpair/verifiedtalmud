import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52b:21-22. Rabbi Yose’s caution as transmitted by Yehuda ben Agra extends even below the baraita’s three-share threshold.
MODEL: Within the two stain cases take each required portion to exceed one bean by at least a unit of the chosen discrete scale. The predicate isolates cases where his caution exceeds the first view.
-/
namespace Talmud.ThreeStainShares
open Catalog

def test (v : Person) (b n : Nat) := v=«rabbi-yose-b-chalafta» ∧ (0<b ∧ 0<n ∧ ¬(∃ x y z : Nat, b<x ∧ b<y ∧ b<z ∧ x+y+z=n))

theorem criterion (b n : Nat) (h : 0<b) (g : 0<n) :
    test «rabbi-yose-b-chalafta» b n ↔ n<3*(b+1) := by
  constructor
  · rintro ⟨_,_,_,h⟩
    apply Classical.byContradiction
    intro e
    exact h ⟨b+1,b+1,n-(2*b+2),by omega⟩
  · intro k
    refine ⟨rfl,h,g,?_⟩
    rintro ⟨x,y,z,q⟩
    omega

theorem boundary (b n : Nat) (h : 0<b) (g : 0<n) (k : test «rabbi-yose-b-chalafta» b n) (t : ¬test «rabbi-yose-b-chalafta» b (n+1)) :
    n=3*b+2 := by
  have u := (criterion b n h g).mp k
  have j := mt (criterion b (n+1) h (by omega)).mpr t
  omega

end Talmud.ThreeStainShares
