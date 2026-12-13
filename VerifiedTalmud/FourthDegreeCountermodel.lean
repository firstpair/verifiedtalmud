import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:2:8. Rabbi Yohanan’s counterexample challenges an unrestricted reading of Rabbi Yose’s inference for sacred food.
MODEL: Test the bridge from disqualifying heave to disqualifying sacred food. Use h and s for the outcomes and d for inclusion within the domain. Flag i represents independent scriptural support for disqualification in the tested case. Do not apply that argument to the counterexample itself.
-/
namespace Talmud.FourthDegreeCountermodel
open Catalog

def test (v w : Person) (d h s i : Prop) := v=«rabbi-yose-b-chalafta» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((d → h → s) ∧ (i → s))

theorem criterion (d : Prop) :
    test «rabbi-yose-b-chalafta» «rabbi-yochanan-b-napacha» d True False False ↔ ¬d := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d h : Prop) :
    test «rabbi-yose-b-chalafta» «rabbi-yochanan-b-napacha» d h False False ∧ ¬test «rabbi-yose-b-chalafta» «rabbi-yochanan-b-napacha» d h False True ↔ ¬d ∨ ¬h := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FourthDegreeCountermodel
