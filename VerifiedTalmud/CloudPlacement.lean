import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 4a:10-11. Rabbi Yose the Galilean places six days within the forty after the revelation. Rabbi Akiva places the cloud before the revelation.
MODEL: Encode whole-day intervals from day zero with the revelation as boundary. Test chronology only.
-/
namespace Talmud.CloudPlacement
open Catalog

def test (v : Person) (start event : Nat) := if v=«rabbi-yose-hagelili» then start=event else start+6=event

theorem separation (x y e : Nat) (a : test «rabbi-yose-hagelili» x e) (b : test «rabbi-akiva» y e) :
    y+6=x ∧ x+40=y+46 := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> omega

theorem noOverlap (x y e n : Nat) (a : test «rabbi-yose-hagelili» x e) (b : test «rabbi-akiva» y e) (h : y≤n) (k : n<y+6) :
    n<x ∧ n<e := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> omega

end Talmud.CloudPlacement
