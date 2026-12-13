import VerifiedTalmud.Catalog

namespace Talmud.PressingReports
open Catalog
set_option autoImplicit false

/- Within Johanan's account, use true for olives and false for grapes. -/
def process (reporter speaker : Person) (olive pure : Prop) :=
  reporter = «rabbi-yochanan-b-napacha» ∧
  ((speaker = «rabbi-eliezer-b-hyrcanus» ∧ olive ∧ pure) ∨
   (speaker = «rabbi-yehoshua-b-hananyah» ∧ (olive ∨ pure)))

theorem difference (o p : Prop) :
    (process «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-hananyah» o p ∧
    ¬process «rabbi-yochanan-b-napacha» «rabbi-eliezer-b-hyrcanus» o p) ↔
    (o ∧ ¬p) ∨ (¬o ∧ p) := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold process
  grind

theorem distinct_report :
    ¬(∀ pure : Prop, process «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-hananyah» False pure)
      ∧ process «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-hananyah» False True := by
  refine ⟨fun h => ?_,⟨rfl,.inr ⟨rfl,.inr trivial⟩⟩⟩
  have := h False
  unfold process at this
  grind

end Talmud.PressingReports
