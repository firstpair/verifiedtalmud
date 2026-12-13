import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:1:26. Samuel’s moment of one in 56848 of an hour follows a threefold division by twenty-four.
MODEL: Compare alternative counts of moments over the same number of whole hours. No identification of the two lengths of a moment is assumed.
-/
namespace Talmud.CompoundMomentRatios
open Catalog

def test (v : Person) (h x y : Nat) := v=«shmuel-(amora)» ∧ (x=24*24*24*h ∧ y=56848*h)

theorem criterion (h x y : Nat) (q : test «shmuel-(amora)» h x y) :
    y-4*x=1552*h ∧ (x=y ↔ h=0) := by
  simp [test] at * <;> omega

theorem boundary (h x y : Nat) (q : test «shmuel-(amora)» h x y) (p : 0<h) :
    4*x<y ∧ y<5*x ∧ y-x=43024*h := by
  simp [test] at * <;> omega

end Talmud.CompoundMomentRatios
