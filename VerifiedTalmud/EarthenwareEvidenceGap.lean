import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 104b:10-12. The exclusion of earthenware by Rabbi Yose HaGelili need not rest on Shmuel’s immersion criterion.
MODEL: Compare explanations for the baraita, not a positive assignment of either rationale. The first test tracks availability of immersion and the second capacity for primary impurity.
-/
namespace Talmud.EarthenwareEvidenceGap
open Catalog

def test (v w : Person) (s i p : Prop) := v=«shmuel-(amora)» ∧ w=«rabbi-yose-hagelili» ∧ ((s ∧ i) ∨ (¬s ∧ p))

theorem criterion (i p : Prop) :
    ¬test «shmuel-(amora)» «rabbi-yose-hagelili» True i p ∧ ¬test «shmuel-(amora)» «rabbi-yose-hagelili» False i p ↔ ¬i ∧ ¬p := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (s i p : Prop) (h : ¬i) (q : p) :
    (test «shmuel-(amora)» «rabbi-yose-hagelili» s i p ↔ ¬s) ∧ ¬test «shmuel-(amora)» «rabbi-yose-hagelili» s False False := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.EarthenwareEvidenceGap
