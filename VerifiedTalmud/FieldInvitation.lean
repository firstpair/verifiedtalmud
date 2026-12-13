import VerifiedTalmud.Catalog

namespace Talmud.FieldInvitation
open Catalog
set_option autoImplicit false

def custody (p : Person) (e g w : Prop) := p=«rav-pappa» ∧ (e ∨ g ∧ w)

theorem guard (e g w : Prop) : (custody «rav-pappa» e g w ∧ ¬custody «rav-pappa» e False w) ↔ ¬e ∧ g ∧ w := by
  unfold custody at *
  grind

theorem permission (e g : Prop) : (custody «rav-pappa» e g True ↔ custody «rav-pappa» e g False) ↔ (g → e) := by
  unfold custody at *
  grind

end Talmud.FieldInvitation
