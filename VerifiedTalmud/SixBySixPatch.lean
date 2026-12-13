import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 1:9:4. Rabbi Yoḥanan answers the wheat and barley objection through a six-by-six patch with the stated spatial qualifications.
MODEL: Test this necessary condition only, using rectangular dimensions and alternative clearing or enclosure.
-/
namespace Talmud.SixBySixPatch
open Catalog

def test (v : Person) (c f : Prop) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ ((c ∨ f) ∧ 6≤x ∧ 6≤y)

theorem criterion (c f : Prop) (x y : Nat) (h : test «rabbi-yochanan-b-napacha» c f x y) (q : x+y≤12) :
    x=6 ∧ y=6 ∧ (c ∨ f) := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (x y : Nat) :
    test «rabbi-yochanan-b-napacha» c True x y ∧ ¬test «rabbi-yochanan-b-napacha» c False x y ↔ ¬c ∧ 6≤x ∧ 6≤y := by
  simp [test] at * <;> grind

end Talmud.SixBySixPatch
