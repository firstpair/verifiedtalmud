import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 45b:7. Rabbi Yose son of Rabbi Yehuda distinguishes prohibited growth from the permitted original tree in the stated chronology.
MODEL: Compare amounts only under that interpretation, with additive measures and no overlapping material.
-/
namespace Talmud.TreeAccretion
open Catalog

def test (v : Person) (original growth : Nat) := if v=«rabbi-yose-b-yehudah» then growth else original+growth

theorem residual (a b : Nat) :
    a+b-test «rabbi-yose-b-yehudah» a b=a := by
  simp [test] at * <;> omega

theorem uniform (a b : Nat) :
    test «rabbi-yose-b-yehudah» a b=a+b ↔ a=0 := by
  simp [test] at * <;> omega

end Talmud.TreeAccretion
