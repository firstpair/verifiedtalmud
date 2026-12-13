import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 24b:12-13. Naḥman bar Yaakov’s reply locates the dispute after judgment in one version and in a promise to pay in Ashi’s version.
MODEL: Compare the predicates identifying disputed cases only. Do not combine the reports into one rule.
-/
namespace Talmud.VerdictAndPromiseVariants
open Catalog

def test (v : Person) (after promise : Prop) := v=«rav-nachman-b-yaakov» ∧ after ∨ v=«rav-ashi» ∧ promise

theorem criterion (a p : Prop) :
    (test «rav-nachman-b-yaakov» a p ↔ test «rav-ashi» a p) ↔ (a ↔ p) := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

theorem boundary (a p : Prop) :
    test «rav-nachman-b-yaakov» a p ∧ ¬test «rav-ashi» a p ↔ a ∧ ¬p := by
  simp [test,«rav-nachman-b-yaakov»,«rav-ashi»] at * <;> grind

end Talmud.VerdictAndPromiseVariants
