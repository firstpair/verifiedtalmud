import VerifiedTalmud.Catalog

namespace Talmud.RemainingApplication
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:6:6.
MODELING: Compare only the effect of omitted remnants. Atoned first denotes the order of the two words in the exposition. -/

def blocking (p : Person) (atonedFirst : Prop) (remnantDone : Prop) (coreDone : Prop) := p=«rabbi-yochanan-b-napacha» ∧ coreDone ∧ (atonedFirst → remnantDone)

def nonblocking (p : Person) (coreDone : Prop) := p=«rabbi-yehoshua-b-levi» ∧ coreDone

theorem differenceTest (atonedFirst : Prop) (remnantDone : Prop) (coreDone : Prop) : nonblocking «rabbi-yehoshua-b-levi» coreDone ∧ ¬blocking «rabbi-yochanan-b-napacha» atonedFirst remnantDone coreDone ↔ coreDone ∧ atonedFirst ∧ ¬remnantDone := by
  unfold blocking nonblocking at *
  grind

theorem readingInsensitive (atonedFirst : Prop) (remnantDone : Prop) (coreDone : Prop) : remnantDone → (blocking «rabbi-yochanan-b-napacha» (¬atonedFirst) remnantDone coreDone ↔ nonblocking «rabbi-yehoshua-b-levi» coreDone) := by
  unfold blocking nonblocking at *
  grind

end Talmud.RemainingApplication
