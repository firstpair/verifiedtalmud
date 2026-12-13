import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalAlarm
open Catalog
set_option autoImplicit false

def beneficiary (p : Person) (v s g : Prop) := p=«rav-zera» ∧ (v ∧ s ∨ ¬v ∧ g)

theorem contrast (s g : Prop) : (beneficiary «rav-zera» True s g ∧ ¬ beneficiary «rav-zera» False s g) ↔ s ∧ ¬g := by
  unfold beneficiary at *
  grind

theorem converge (s g : Prop) : (beneficiary «rav-zera» True s g ↔ beneficiary «rav-zera» False s g) ↔ (s ↔ g) := by
  unfold beneficiary at *
  grind

end Talmud.SabbaticalAlarm
