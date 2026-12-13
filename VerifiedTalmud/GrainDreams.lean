import VerifiedTalmud.Catalog

namespace Talmud.GrainDreams
open Catalog

/- SOURCE: Berakhot 57a:5.
MODELING: Formalize two signs in Rabbi Hiyya bar Abba's exposition and Rabbi Zeira's autobiographical condition on departure. Use ordered times permitting the same unit for dream and departure. No predictive validity or converse is asserted. -/

def signs (p : Person) (peace : Prop) (forgiven : Prop) (wheat : Prop) (barley : Prop) := p=«rabbi-chiyya-b-abba» ∧ (wheat → peace) ∧ (barley → forgiven)

def departure (p : Person) (dream : Nat) (journey : Nat) (barley : Prop) (ascends : Prop) := p=«rav-zera» ∧ (ascends → barley ∧ dream≤journey)

theorem linkedSign (dream : Nat) (journey : Nat) (peace : Prop) (forgiven : Prop) (wheat : Prop) (barley : Prop) (ascends : Prop) : signs «rabbi-chiyya-b-abba» peace forgiven wheat barley → departure «rav-zera» dream journey barley ascends → ascends → forgiven ∧ dream≤journey := by
  unfold signs departure at *
  grind

theorem differentSigns (dream : Nat) (journey : Nat) (forgiven : Prop) (barley : Prop) : (signs «rabbi-chiyya-b-abba» False forgiven False barley ∧ departure «rav-zera» dream journey barley True) ↔ forgiven ∧ barley ∧ dream≤journey := by
  unfold signs departure at *
  grind

end Talmud.GrainDreams
