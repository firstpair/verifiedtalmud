import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:3:3. Rabbi Yoḥanan’s answer limits proportional mixing to pieces up to olive size.
MODEL: Use positive olive units and two representative pieces. Test only the size limit, without assuming uniformity of an actual mixture.
-/
namespace Talmud.OliveMixingBound
open Catalog

def test (v : Person) (olive first second : Nat) := v=«rabbi-yochanan-b-napacha» ∧ first≤olive ∧ second≤olive

theorem criterion (o a b : Nat) (h : test «rabbi-yochanan-b-napacha» o a b) :
    a+b=2*o ↔ a=o ∧ b=o := by
  simp [test] at * <;> grind

theorem boundary (o a b k : Nat) (h : test «rabbi-yochanan-b-napacha» o a b) (_x : k≤b) :
    test «rabbi-yochanan-b-napacha» o (a+k) (b-k) ↔ k≤o-a := by
  simp [test] at * <;> grind

end Talmud.OliveMixingBound
