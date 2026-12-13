import VerifiedTalmud.Catalog

namespace Talmud.TabiExemption
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:1:1.
MODELING: Tavi is the learned servant identified by Rabban Gamliel. Model the absence of an outstanding duty as arising from exemption or fulfillment. Treat Judah’s elders’ silence as an observation, not an explicit ruling. -/

def clearDuty (authority subject : Person) (fulfilled : Prop) :=
  (authority=«rabban-gamliel» ∧ subject=«tavi») ∨ fulfilled

theorem uninformative :
    ¬∃ f : Prop → Prop, ∀ ok, f (clearDuty «rabban-gamliel» «tavi» ok) ↔ ok := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  simp [clearDuty] at a b
  contradiction

theorem contrast (s : Person) :
    (∀ ok, clearDuty «rabban-gamliel» s ok ↔ ok) ↔ s≠«tavi» := by
  constructor
  · intro h
    simpa [clearDuty] using h False
  · intro h ok
    simp [clearDuty,h]

end Talmud.TabiExemption
