import VerifiedTalmud.Catalog

namespace Talmud.SynagogueContrast
open Catalog
set_option autoImplicit false

def useCase (p : Person) (s e : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((e ↔ s))

theorem identify (s a t e : Prop) (h : useCase «rabbi-yehoshua-b-levi» s a) (k : useCase «rabbi-yehoshua-b-levi» t e) (x : a) (y : ¬e) : s ∧ ¬t := by
  unfold useCase at *
  grind

theorem same (s a e : Prop) (h : useCase «rabbi-yehoshua-b-levi» s a) (k : useCase «rabbi-yehoshua-b-levi» s e) : a ↔ e := by
  unfold useCase at *
  grind

end Talmud.SynagogueContrast
