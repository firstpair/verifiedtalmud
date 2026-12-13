import VerifiedTalmud.Catalog

namespace Talmud.ReceiptByFather
open Catalog

/- SOURCE: Gittin 64b:4.
MODELING: Model effective receipt among the two stated recipients with the custody condition held common. Father denotes receipt by him instead of by the daughter. -/

def general (capable : Prop) := capable

def limited (p : Person) (capable : Prop) (father : Prop) := p=«rabbi-yehudah-b-ilai» ∧ capable ∧ father

theorem scopeOfDisagreement (capable : Prop) (father : Prop) : general capable ∧ ¬limited «rabbi-yehudah-b-ilai» capable father ↔ capable ∧ ¬father := by
  unfold general limited at *
  grind

theorem changingTheRecipient (capable : Prop) (father : Prop) : ¬(limited «rabbi-yehudah-b-ilai» capable father ↔ limited «rabbi-yehudah-b-ilai» capable (¬father)) ↔ capable := by
  unfold limited at *
  grind

end Talmud.ReceiptByFather
