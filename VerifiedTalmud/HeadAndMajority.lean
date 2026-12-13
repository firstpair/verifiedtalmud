import VerifiedTalmud.Catalog

namespace Talmud.HeadAndMajority
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:6:3.
MODELING: Isolate Yosef's double condition for telling someone to leave. Measure the majority in arbitrary whole units, counting each inside or outside once. -/

def enough (p : Person) (inside : Nat) (outside : Nat) (head : Prop) := p=«rav-yosef-b-chiyya» ∧ head ∧ outside<inside

theorem tieIsInsufficient (inside : Nat) (outside : Nat) (head : Prop) : inside=outside → ¬enough «rav-yosef-b-chiyya» inside outside head := by
  unfold enough at *
  grind

theorem crossingTheThreshold (inside : Nat) (outside : Nat) (entering : Nat) (head : Prop) : entering≤outside → (enough «rav-yosef-b-chiyya» (inside+entering) (outside-entering) head ↔ head ∧ outside<inside+2*entering) := by
  unfold enough at *
  grind

end Talmud.HeadAndMajority
