import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 76a:2. Rava restricts the location to which Shmuel’s conditional reopening test applies.
MODEL: Let l mark the specified location and r the stated counterfactual. Compare this particular ground for disqualification with an unqualified extension. Do not infer fitness on other grounds.
-/
namespace Talmud.ReopeningScopeRestriction
open Catalog

def test (v w : Person) (u l r : Prop) := v=«shmuel-(amora)» ∧ w=«rava» ∧ (r ∧ (u → l))

theorem criterion (l r : Prop) :
    test «shmuel-(amora)» «rava» False l r ∧ ¬test «shmuel-(amora)» «rava» True l r ↔ r ∧ ¬l := by
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

theorem boundary (u l : Prop) :
    (test «shmuel-(amora)» «rava» u l True ↔ test «shmuel-(amora)» «rava» u l False) ↔ u ∧ ¬l := by
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

end Talmud.ReopeningScopeRestriction
