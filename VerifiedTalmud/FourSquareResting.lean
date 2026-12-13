import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 85b:5-6. Rabbi Yohanan allows resting a burden on a place lacking four by four without exchanging loads across domains.
MODEL: Use integral handbreadths and rectangular supports in the cited biblical-domain case alone.
-/
namespace Talmud.FourSquareResting
open Catalog

def test (v : Person) (e : Prop) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (¬e ∧ (x<4 ∨ y<4))

theorem criterion (x y : Nat) (_h : test «rabbi-yochanan-b-napacha» False x y) :
    ¬test «rabbi-yochanan-b-napacha» False (x+1) (y+1) ↔ 3≤x ∧ 3≤y := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rabbi-yochanan-b-napacha» False x y ∧ ¬test «rabbi-yochanan-b-napacha» True x y ↔ x<4 ∨ y<4 := by
  simp [test] at * <;> grind

end Talmud.FourSquareResting
