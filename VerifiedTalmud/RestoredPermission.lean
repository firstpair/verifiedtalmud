import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 41a:8-9. Rava explains Rav’s restoration after the betrothed sister’s death. Shmuel disagrees.
MODEL: Assume initial eligibility. Compare restoration versus persistence after a temporary bar, with an independent bar modeled separately.
-/
namespace Talmud.RestoredPermission
open Catalog

def test (v : Person) (prior current : Prop) := ¬current ∧ (v=«rav» ∨ ¬prior)

theorem gap (p c : Prop) :
    (test «rav» p c ∧ ¬test «shmuel-(amora)» p c) ↔ p ∧ ¬c := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem history (p c : Prop) (h : test «rav» p c) :
    test «shmuel-(amora)» p c ↔ ¬p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RestoredPermission
