import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:2:2-3. Rabbi Yohanan transmits Rabbi Yannai’s analogy across distinct kinds, followed by the two wheat varieties.
MODEL: Use classification codes for kinds, with white and brown wheat sharing one code. Test the species obstacle alone, not all prerequisites for separation.
-/
namespace Talmud.GrainKindExchange
open Catalog

def test (v w : Person) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yannai» ∧ (x≠y)

theorem criterion (x y z : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-yannai» x z) :
    test «rabbi-yochanan-b-napacha» «rabbi-yannai» x y ∨ test «rabbi-yochanan-b-napacha» «rabbi-yannai» y z := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

theorem boundary (x y z : Nat) (q : ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» x y) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yannai» x z ↔ test «rabbi-yochanan-b-napacha» «rabbi-yannai» z y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

end Talmud.GrainKindExchange
