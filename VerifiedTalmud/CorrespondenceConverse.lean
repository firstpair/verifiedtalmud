import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 20a:6-7. Rabbi Yirmeya reports Shmuel’s positive correspondence rule, followed by a negative inference.
MODEL: Separate the stated transfer of validity from the stronger converse invoked in seeking an exclusion. The variables refer only to the two corresponding legal classifications.
-/
namespace Talmud.CorrespondenceConverse
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabbi-yirmeyah» ∧ w=«shmuel-(amora)» ∧ (a → b)

theorem criterion (a b : Prop) (h : test «rabbi-yirmeyah» «shmuel-(amora)» a b) :
    (¬a → ¬b) ↔ (a ↔ b) := by
  simp [test,«rabbi-yirmeyah»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yirmeyah» «shmuel-(amora)» a b ∧ ¬(¬a → ¬b) ↔ ¬a ∧ b := by
  simp [test,«rabbi-yirmeyah»,«shmuel-(amora)»] at * <;> grind

end Talmud.CorrespondenceConverse
