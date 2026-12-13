import VerifiedTalmud.Catalog

namespace Talmud.FastSequence
open Catalog
set_option autoImplicit false

/- Model only the interpretive dispute over court-decreed interruptions. -/
def exempted (p : Person) (priorStage : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∨
  (p = «rabbi-shmuel-b-yitzhak» ∧ priorStage)

theorem divergence (s : Prop) :
    (exempted «rabbi-yochanan-b-napacha» s ∧ ¬exempted «rabbi-shmuel-b-yitzhak» s) ↔ ¬s := by
  have h : «rabbi-shmuel-b-yitzhak» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [exempted,h]

theorem test_pair (s t : Prop) :
    (exempted «rabbi-shmuel-b-yitzhak» s ↔ exempted «rabbi-shmuel-b-yitzhak» t) ↔
    (s ↔ t) := by
  have h : «rabbi-shmuel-b-yitzhak» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [exempted,h]

theorem staged_only :
    ∃ f g : Prop → Prop, (∀ s, s → (f s ↔ g s)) ∧
    (∀ s, f s ↔ exempted «rabbi-shmuel-b-yitzhak» s) ∧
    (∀ s, g s ↔ exempted «rabbi-yochanan-b-napacha» s) ∧ ¬(f False ↔ g False) := by
  have h : «rabbi-shmuel-b-yitzhak» ≠ «rabbi-yochanan-b-napacha» := by decide
  exact ⟨fun s => s,fun _ => True,by simp [exempted,h]⟩

end Talmud.FastSequence
