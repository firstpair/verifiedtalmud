import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 52a:8. The Gemara invokes the six disputed items attributed to Rabbi Akiva to test the grouping of spine and skull.
MODEL: Five earlier units are counted separately. A hidden merger is a hypothetical challenge to the count alone.
-/
namespace Talmud.SixItemTally
open Catalog

def test (v : Person) (last merged : Nat) := v=«rabbi-akiva» ∧ merged≤5 ∧ 5-merged+last=6

theorem forced (n : Nat) :
    test «rabbi-akiva» n 0 ↔ n=1 := by
  simp [test] at * <;> omega

theorem counterfactual (m : Nat) :
    test «rabbi-akiva» 2 m ↔ m=1 := by
  simp [test] at * <;> omega

end Talmud.SixItemTally
