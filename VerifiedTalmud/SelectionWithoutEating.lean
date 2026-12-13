import VerifiedTalmud.Catalog

namespace Talmud.SelectionWithoutEating
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:6:3.
MODELING: Represent Eleazar's contrast using only the paired purification offerings for one transgression. First and second are permissions to eat. Selection by the altar settles atonement without identifying an edible item. -/

def ruling (p : Person) (atoned : Prop) (first : Prop) (second : Prop) := p=«rabbi-elazar-b-pedat» ∧ atoned ∧ ¬first ∧ ¬second

def selection (atoned : Prop) (first : Prop) (second : Prop) := atoned → first ∨ second

theorem failedTransfer (atoned : Prop) (first : Prop) (second : Prop) : ruling «rabbi-elazar-b-pedat» atoned first second → ¬selection atoned first second := by
  unfold ruling selection at *
  grind

theorem whatTheBansProve (atoned : Prop) (first : Prop) (second : Prop) : ¬first → ¬second → (selection atoned first second ↔ ¬atoned) ∧ (ruling «rabbi-elazar-b-pedat» atoned first second ↔ atoned) := by
  unfold ruling selection at *
  grind

end Talmud.SelectionWithoutEating
