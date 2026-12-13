import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 40b:9-10. Rav Yehuda counts eleven expressions for seven interrogations and three verbal analogies, leaving one.
MODEL: Assign each expression once before interpreting the residue.
-/
namespace Talmud.ElevenExpressions
open Catalog

def test (v : Person) (questions analogies spare : Nat) := v=«rav-yehudah-b-yechezkel» ∧ questions+analogies+spare=11

theorem residue (n : Nat) :
    test «rav-yehudah-b-yechezkel» 7 3 n ↔ n=1 := by
  simp [test] at * <;> omega

theorem compensate (a b x y : Nat) (h : test «rav-yehudah-b-yechezkel» a b 1) (k : test «rav-yehudah-b-yechezkel» x y 1) :
    a-x=y-b := by
  simp [test] at * <;> omega

end Talmud.ElevenExpressions
