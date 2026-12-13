import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 7b:9. Rabbi Meir reckons a high recess by possible carving, while the Rabbis require actual size.
MODEL: Use rectangular dimensions and independently available increases in handbreadths, above ten with a hole already present.
-/
namespace Talmud.WallCompletion
open Catalog

def test (v : Person) (w h x y : Nat) := v=«rabbi-meir» ∧ 4≤w+x ∧ 4≤h+y

theorem budget (w h k : Nat) :
    (∃ x y, x+y≤k ∧ test «rabbi-meir» w h x y) ↔ 4-w+(4-h)≤k := by
  constructor
  · rintro ⟨x,y,hk,hp⟩; unfold test at hp; omega
  · intro hh; exact ⟨4-w,4-h,hh,by simp [test]; omega⟩

theorem exception (w h x y : Nat) (_a : test «rabbi-meir» w h x y) :
    ¬test «rabbi-meir» w h 0 0 ↔ w<4 ∨ h<4 := by
  simp [test] at * <;> omega

end Talmud.WallCompletion
