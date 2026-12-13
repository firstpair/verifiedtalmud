import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 31b:5-6. Yoḥanan’s two-three-one example contrasts with tent and tail shapes, through two alternative transmitters.
MODEL: Test only strictly increasing or decreasing line lengths in a block of three. Passing this exclusion is not a declaration of general fitness.
-/
namespace Talmud.MezuzahLineOrder
open Catalog

def shape (v : Person) (a b c : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ ¬(a<b ∧ b<c) ∧ ¬(c<b ∧ b<a)

theorem extreme (a b c : Nat) (h : a≠b) (k : b≠c) :
    shape «rabbi-yochanan-b-napacha» a b c ↔ b<min a c ∨ max a c<b := by
  simp [shape]; omega

theorem noTotal :
    ¬∃ f : Nat → Prop, ∀ a b c, shape «rabbi-yochanan-b-napacha» a b c ↔ f (a+b+c) := by
  rintro ⟨f,h⟩; have a:=h 2 3 1; have b:=h 1 2 3; simp [shape] at a b; grind

end Talmud.MezuzahLineOrder
