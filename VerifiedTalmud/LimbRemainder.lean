import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:6:4. Rabbi Eleazar asks about most of a limb completing a majority.
MODEL: Compare counting the part outside with crediting the whole limb. The comparison leaves the question open.
-/
namespace Talmud.LimbRemainder
open Catalog

def test (v : Person) (whole prior limb part : Nat) := v=«rabbi-elazar-b-pedat» ∧ limb<2*part ∧ part≤limb ∧ 2*(prior+part)≤whole ∧ whole<2*(prior+limb)

theorem strict (w p l x : Nat) (h : test «rabbi-elazar-b-pedat» w p l x) :
    x<l ∧ 3≤l := by
  simp [test] at * <;> omega

theorem witness (n : Nat) :
    test «rabbi-elazar-b-pedat» (2*n+4) n 3 2 ∧ 2*(n+2)=2*n+4 := by
  simp [test] at * <;> omega

end Talmud.LimbRemainder
