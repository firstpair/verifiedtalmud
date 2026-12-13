import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 4b:7. Rav Anan cites Shmuel’s permission for the idolatry case as an alternative to permitting the same-matter offender.
MODEL: Model a counterexample to general permission by keeping the cited case distinct from habitual violation of the matter at issue. The latter exclusion is the dialectical proposal, not a separate attribution to Shmuel.
-/
namespace Talmud.SameMatterException
open Catalog

def test (v w : Person) (i s : Prop) := v=«rav-anan» ∧ w=«shmuel-(amora)» ∧ (i ∧ ¬s)

theorem criterion (i : Prop) :
    test «rav-anan» «shmuel-(amora)» i False ∧ ¬test «rav-anan» «shmuel-(amora)» i True ↔ i := by
  simp [test,«rav-anan»,«shmuel-(amora)»] at * <;> grind

theorem boundary (i s : Prop) :
    (test «rav-anan» «shmuel-(amora)» i s ↔ (i ∨ s)) ↔ ¬s := by
  simp [test,«rav-anan»,«shmuel-(amora)»] at * <;> grind

end Talmud.SameMatterException
