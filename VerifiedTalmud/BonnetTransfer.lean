import VerifiedTalmud.Catalog

namespace Talmud.BonnetTransfer
open Catalog
set_option autoImplicit false

def form (p : Person) (land money deed holding drawing : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ ((land ∧ (money ∨ deed ∨ holding)) ∨ (¬land ∧ drawing))

theorem oral_alone (land : Prop) :
    ¬form «rabbi-eliezer-b-hyrcanus» land False False False False := by
  simp [form]

theorem uncertainty (m d h x : Prop) :
    (∀ land : Prop, form «rabbi-eliezer-b-hyrcanus» land m d h x) ↔ x ∧ (m ∨ d ∨ h) := by
  constructor
  · intro a
    have b := a True
    have c := a False
    unfold form at b c
    grind
  · intro a land
    unfold form
    grind

end Talmud.BonnetTransfer
