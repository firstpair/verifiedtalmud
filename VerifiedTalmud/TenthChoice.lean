import VerifiedTalmud.Catalog

namespace Talmud.TenthChoice
open Catalog
set_option autoImplicit false

/- Keep separate the broad candidate class and the special
   condition imposed by the answer. This concerns designation only. -/
def candidate (objector : Person) (lesser intended : Prop) :=
  objector = «rav-yitzhak-b-rabbi» ∧ lesser ∧ intended

def survives (lesser intended tenth : Prop) :=
  lesser ∧ intended ∧ tenth

theorem loss (l i t : Prop) :
    candidate «rav-yitzhak-b-rabbi» l i ∧ ¬survives l i t ↔ l ∧ i ∧ ¬t := by
  unfold candidate survives
  grind

theorem class_alone (f : Prop → Prop → Prop) :
    ¬∀ l i t, candidate «rav-yitzhak-b-rabbi» l i → (f l i ↔ survives l i t) := by
  intro h
  have yes := h True True True ⟨rfl,trivial,trivial⟩
  have no := h True True False ⟨rfl,trivial,trivial⟩
  simp [survives] at yes no
  exact no yes

end Talmud.TenthChoice
