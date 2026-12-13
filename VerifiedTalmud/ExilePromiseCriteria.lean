import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 94a:14. Rav and Samuel give contrasting assessments of promising a comparable land, with individual assignments unstated.
MODEL: Let s indicate a stronger promise instead of parity. Use the two objections together as a decision model. A stronger promise alone offers improvement a but costs credibility c. Let n mark listeners requiring improvement and p a credible acceptable pitch.
-/
namespace Talmud.ExilePromiseCriteria
open Catalog

def test (v w : Person) (s a c n p : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((s ↔ a) ∧ (¬s ↔ c) ∧ (p ↔ c ∧ (n → a)))

theorem criterion (s a c n : Prop) (q : test «rav» «shmuel-(amora)» s a c n True) :
    ¬n ∧ ¬s ∧ ¬test «rav» «shmuel-(amora)» (¬s) (¬a) (¬c) n True := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s a c n p : Prop) (q : test «rav» «shmuel-(amora)» s a c n p) :
    (¬p ∧ c ↔ ¬s ∧ n) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ExilePromiseCriteria
