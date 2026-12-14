import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 6b:1-5. Rabbi Yohanan and Rabbi Elazar differ about judicial recovery of fixed interest.
MODEL: Separate fixed interest f from lesser interest b and assume both are already paid. Record the amount returned through court alone.
-/
namespace Talmud.FixedInterestRemedy
open Catalog

def test (v : Person) (f x : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ x=0) ∨ (v=«rabbi-elazar-b-pedat» ∧ x=f)

theorem criterion (f x y : Nat) (h : test «rabbi-yochanan-b-napacha» f x) (p : test «rabbi-elazar-b-pedat» f y) :
    (x=y ↔ f=0) ∧ y-x=f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (f b x : Nat) (h : test «rabbi-elazar-b-pedat» f x) :
    f+b-x=b ∧ (test «rabbi-yochanan-b-napacha» f x ↔ f+b=b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.FixedInterestRemedy
