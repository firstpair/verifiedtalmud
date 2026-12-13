import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:2:1-2. Rabbi Eliezer gives the whole tithe to the eligible workers who took the field on that understanding.
MODEL: For silence compare the implicit grant to a proportional default. Use integral tithe portions for owner and workers, reading the discussion’s maaser apart from the opening terumah wording.
-/
namespace Talmud.SharecropperTitheDefault
open Catalog

def test (v : Person) (x y t : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (t=x+y)

theorem criterion  (x y t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x y t) :
    t=x ↔ y=0 := by
  simp [test] at * <;> grind

theorem boundary (x y t u v : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x y t) (q : test «rabbi-eliezer-b-hyrcanus» u v t) :
    x<u ↔ v<y := by
  simp [test] at * <;> grind

end Talmud.SharecropperTitheDefault
