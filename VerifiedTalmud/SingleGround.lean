import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:6:5. An initial inference doubles liability in the eligible-parent case. Rabbi Yoḥanan’s reported reading keeps the maternal ground alone throughout.
MODEL: Compare independent instances in the two classes. The initial inference is not treated as an uncontested attribution.
-/
namespace Talmud.SingleGround
open Catalog

def test (v : Person) (eligible other : Nat) := eligible+other+(if v=«rabbi-yochanan-b-napacha» then 0 else eligible)

theorem difference (e n : Nat) :
    2*e+n-test «rabbi-yochanan-b-napacha» e n=e := by
  simp [test] at * <;> omega

theorem recover (e n x y : Nat) (h : test «rabbi-yochanan-b-napacha» e n=test «rabbi-yochanan-b-napacha» x y) :
    2*e+n=2*x+y ↔ e=x ∧ n=y := by
  simp [test] at * <;> omega

end Talmud.SingleGround
