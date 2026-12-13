import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 78a:7-8. Rava objects from dough with wheat flavor even though rice is the majority, invoking Passover against a rabbinic-only answer.
MODEL: Model the counterexample to a majority requirement alone. Flavor is an independent observation, not a function of the ratio.
-/
namespace Talmud.RavaDoughWitness
open Catalog

def test (v : Person) (wheat rice : Nat) (taste : Prop) := v=«rava» ∧ 0<wheat ∧ wheat<rice ∧ taste

theorem increase (w r n : Nat) (t : Prop) (h : test «rava» w r t) :
    test «rava» w (r+n) t := by
  simp [test] at * <;> grind

theorem cutoff (w r n : Nat) (t : Prop) (h : test «rava» w r t) :
    test «rava» (w+n) r t ↔ n<r-w := by
  simp [test] at * <;> grind

end Talmud.RavaDoughWitness
