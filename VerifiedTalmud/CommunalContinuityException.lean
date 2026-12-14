import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 15b:3-4. Rav Pappa distinguishes prior atonement from turnover of communal membership.
MODEL: Consider the stricter view of prior atonement and contrast individual and collective ownership under the proposed analogy.
-/
namespace Talmud.CommunalContinuityException
open Catalog

def test (v : Person) (c a d : Prop) := v=«rav-pappa» ∧ (a ∨ (d ∧ ¬c))

theorem criterion (a d : Prop) :
    test «rav-pappa» False a d ∧ ¬test «rav-pappa» True a d ↔ ¬a ∧ d := by
  simp [test] at * <;> grind

theorem boundary (c a : Prop) :
    (test «rav-pappa» c a True ↔ test «rav-pappa» c a False) ↔ c ∨ a := by
  simp [test] at * <;> grind

end Talmud.CommunalContinuityException
