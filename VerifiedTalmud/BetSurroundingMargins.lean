import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:9:6. Zeira reports Ashian bar Nidba on the bet whose hole requires parchment around it on every side.
MODEL: Adopt the parchment reading and model a rectangular hole in a rectangular interior with integral margins and no other defects.
-/
namespace Talmud.BetSurroundingMargins
open Catalog

def test (v : Person) (width height holeWidth holeHeight left top : Nat) := v=«ashian-b-nidba» ∧ 0<left ∧ left+holeWidth<width ∧ 0<top ∧ top+holeHeight<height

theorem criterion (w h a b : Nat) :
    (∃ x y, test «ashian-b-nidba» w h a b x y) ↔ a+2≤w ∧ b+2≤h := by
  constructor
  · rintro ⟨x,y,_,k,l,m,n⟩
    omega
  · intro h
    exact ⟨1,1,rfl,by omega⟩

theorem boundary (a b x y : Nat) :
    test «ashian-b-nidba» (a+2) (b+2) a b x y ↔ x=1 ∧ y=1 := by
  simp [test] at * <;> grind

end Talmud.BetSurroundingMargins
