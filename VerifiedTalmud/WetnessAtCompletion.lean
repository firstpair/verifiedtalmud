import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 23a:12. Rabba bar Sheila transmits Samuel’s solution that moisture may persist until the tube becomes a vessel.
MODEL: Use a prior contact t, completion c and an exclusive drying endpoint e. Concern requires continuing moisture at completion, with no later contact in this scenario.
-/
namespace Talmud.WetnessAtCompletion
open Catalog

def test (v w : Person) (t c e : Nat) := v=«rabba-bar-sheila» ∧ w=«shmuel-(amora)» ∧ (t<c ∧ c<e)

theorem criterion (t c e : Nat) (q : test «rabba-bar-sheila» «shmuel-(amora)» t c e) :
    2≤e-t ∧ c-t<e-t := by
  simp [test,«rabba-bar-sheila»,«shmuel-(amora)»] at * <;> grind

theorem boundary (t c e x : Nat) (q : test «rabba-bar-sheila» «shmuel-(amora)» t c e) :
    test «rabba-bar-sheila» «shmuel-(amora)» t (c+x) e ↔ x<e-c := by
  simp [test,«rabba-bar-sheila»,«shmuel-(amora)»] at * <;> grind

end Talmud.WetnessAtCompletion
