import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 8b:17. Rav Aha bar Yaakov’s proposed testimony explanation encounters an objection about witness eligibility in the parallel case.
MODEL: Test reciprocal use of a false-witness interpretation by requiring eligibility in each direction. A one-direction reading is distinguished from the demand to apply the same explanation symmetrically.
-/
namespace Talmud.WitnessCapacityObjection
open Catalog

def test (v : Person) (a b c : Prop) := v=«rav-aha-b-yaakov» ∧ (a ∧ (c → b))

theorem criterion (a b : Prop) :
    test «rav-aha-b-yaakov» a b False ∧ ¬test «rav-aha-b-yaakov» a b True ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rav-aha-b-yaakov» a b c) (q : ¬b) :
    a ∧ ¬c ∧ ¬test «rav-aha-b-yaakov» b a False := by
  simp [test] at * <;> grind

end Talmud.WitnessCapacityObjection
