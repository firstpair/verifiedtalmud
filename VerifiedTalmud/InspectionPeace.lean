import VerifiedTalmud.Catalog

namespace Talmud.InspectionPeace
open Catalog
set_option autoImplicit false

def risk (p : Person) (o a : Prop) := p=«rav-zera» ∧ o ∧ a

theorem change (o a : Prop) : ¬(risk «rav-zera» o a ↔ risk «rav-zera» (¬o) a) ↔ a := by
  unfold risk at *
  grind

theorem diagnose (o a : Prop) (x : ¬risk «rav-zera» o a) : (o → ¬a) ∧ (a → ¬o) := by
  unfold risk at *
  grind

end Talmud.InspectionPeace
