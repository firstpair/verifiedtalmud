import VerifiedTalmud.Catalog

namespace Talmud.WideningAccounts
open Catalog
set_option autoImplicit false

def aggravates (p : Person) (v h s : Prop) := p=«rav-ashi» ∧ (v ∧ h ∨ ¬v ∧ s)

theorem split (h s : Prop) : (aggravates «rav-ashi» True h s ∧ ¬ aggravates «rav-ashi» False h s ∨ ¬ aggravates «rav-ashi» True h s ∧ aggravates «rav-ashi» False h s) ↔ (h ↔ ¬s) := by
  unfold aggravates at *
  grind

theorem unanimity (h s : Prop) : ((∀ v, aggravates «rav-ashi» v h s) ↔ h ∧ s) ∧ ((∀ v, ¬ aggravates «rav-ashi» v h s) ↔ ¬h ∧ ¬s) := by
  unfold aggravates at *
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · have a := h True
    have b := h False
    grind
  · grind
  · have a := h True
    have b := h False
    grind
  · grind

end Talmud.WideningAccounts
