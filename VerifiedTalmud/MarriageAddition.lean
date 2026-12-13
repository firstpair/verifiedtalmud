import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 17b:8-9. Rabbi Elazar ben Azarya ties the written addition to marriage. An opposing reading gives the entire amount even at betrothal.
MODEL: Fix an enforceable written base and test only the supplement.
-/
namespace Talmud.MarriageAddition
open Catalog

def test (v : Person) (married : Bool) (base extra : Nat) := base+(if v=«rabbi-elazar-b-azaryah» ∧ !married then 0 else extra)

theorem difference (b e : Nat) :
    test «rabbi-elazar-b-azaryah» true b e-test «rabbi-elazar-b-azaryah» false b e=e := by
  simp [test] at * <;> omega

theorem mask (b e : Nat) :
    test «rabbi-elazar-b-azaryah» false b e=b+e ↔ e=0 := by
  simp [test] at * <;> omega

end Talmud.MarriageAddition
