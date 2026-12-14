import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 13a:6. Shmuel qualifies Rabban Shimon ben Gamliel’s permission for guests.
MODEL: Model the attempted objection from familiar diners and its rejection through an additional distinguishing circumstance. Track force of analogy rather than a final ruling.
-/
namespace Talmud.SharedTableAnalogy
open Catalog

def test (v w : Person) (f d : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«shmuel-(amora)» ∧ (f ∧ ¬d)

theorem criterion (f d : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» «shmuel-(amora)» f False ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «shmuel-(amora)» f d ↔ f ∧ d := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«shmuel-(amora)»] at * <;> grind

theorem boundary (f d : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» «shmuel-(amora)» f d ↔ test «rabban-shimon-b-gamliel-(ii)» «shmuel-(amora)» (¬f) d) ↔ d := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«shmuel-(amora)»] at * <;> grind

end Talmud.SharedTableAnalogy
