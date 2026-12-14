import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 2a:3-4. Rav Aha challenges unconditional permission from the word everyone and Rav Ashi distinguishes legal effect.
MODEL: The substitution example concerns a prohibited yet effective act. Compare rules inferring permission universally or only in the absence of an express qualification.
-/
namespace Talmud.EveryoneSubstitutionInference
open Catalog

def test (v w : Person) (u q p : Prop) := v=«rav-aha-b-rava» ∧ w=«rav-ashi» ∧ ((u ∨ ¬q) → p)

theorem criterion (q p : Prop) :
    test «rav-aha-b-rava» «rav-ashi» False q p ∧ ¬test «rav-aha-b-rava» «rav-ashi» True q p ↔ q ∧ ¬p := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> grind

theorem boundary (u q : Prop) (h : test «rav-aha-b-rava» «rav-ashi» u q False) :
    ¬u ∧ ¬test «rav-aha-b-rava» «rav-ashi» u (¬q) False := by
  simp [test,«rav-aha-b-rava»,«rav-ashi»] at * <;> grind

end Talmud.EveryoneSubstitutionInference
