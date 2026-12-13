import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 73b:12-13. Ashi appeals to Yishmael son of Yoḥanan ben Beroka. The reply questions whether waiting for decay rules out an inherent defect.
MODEL: Test the inference under the proposed school rule that even an inherent defect can require waiting. Only this evidential question is modeled.
-/
namespace Talmud.DecayProofObjection
open Catalog

def test (v : Person) (authority : Person) (broader inherent : Prop) := v=«rav-ashi» ∧ authority=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (¬inherent ∨ broader)

theorem criterion (b : Prop) :
    (∀ i : Prop, test «rav-ashi» «rabbi-yishmael-b-yohanan-b-berokah» b i → ¬i) ↔ ¬b := by
  constructor
  · intro h x
    exact h True (by simp [test,x]) trivial
  · intro h i k
    simpa [test,h] using k

theorem boundary (b : Prop) :
    test «rav-ashi» «rabbi-yishmael-b-yohanan-b-berokah» b True ∧ test «rav-ashi» «rabbi-yishmael-b-yohanan-b-berokah» b False ↔ b := by
  simp [test,«rav-ashi»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

end Talmud.DecayProofObjection
