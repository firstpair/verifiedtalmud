import VerifiedTalmud.Catalog

namespace Talmud.PriorDedication
open Catalog
set_option autoImplicit false

/- Rav Oshaya asks whether physical removal and prior dedication
   give the same answer. True means barred by the payment rule. -/
def alternatives (asker : Person) (extant dedicated barred : Prop) :=
  asker = «rabbi-oshaya» ∧
    ((barred ↔ extant) ∨ (barred ↔ extant ∧ ¬dedicated))

theorem separation (e d : Prop) :
    alternatives «rabbi-oshaya» e d True ∧ alternatives «rabbi-oshaya» e d False
      ↔ e ∧ d := by
  unfold alternatives
  grind

theorem consensus (e d b : Prop) (h : alternatives «rabbi-oshaya» e d b)
    (gone : ¬e) : ¬b := by
  unfold alternatives at h
  grind

theorem inference_fails :
    ¬∀ e d, alternatives «rabbi-oshaya» e d False → ¬e := by
  intro rule
  exact rule True True ⟨rfl,.inr (by simp)⟩ trivial

end Talmud.PriorDedication
