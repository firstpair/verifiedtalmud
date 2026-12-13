import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 12b:11. Rav lacked food. Shmuel’s disapproval is explained either by an incomplete report or by the special standard for a prominent person.
MODEL: Test the explanations conditionally in a case of actual need. Keep the two resolutions distinct.
-/
namespace Talmud.HarvestDisapproval
open Catalog

def test (v : Person) (informed prominent stricter : Prop) := v=«rav» ∧ ¬(prominent ∧ stricter) ∨ v=«shmuel-(amora)» ∧ (¬informed ∨ prominent ∧ stricter)

theorem criterion (i p s : Prop)  :
    test «shmuel-(amora)» i p s ∧ ¬test «rav» i p s ↔ p ∧ s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (i p : Prop) :
    test «shmuel-(amora)» i p True ∧ ¬test «shmuel-(amora)» i p False ↔ i ∧ p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.HarvestDisapproval
