import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalSigns
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:2:2.
MODELING: Interpret reciprocal borrowing as providing two independently sufficient grounds for ritual impurity. Do not assign a final outcome to the concluding question or make medical claims. -/

def first (blood : Prop) := blood

def extended (p : Person) (blood : Prop) (dissolves : Prop) := p=«rabbi-shimon-b-lakish» ∧ (blood ∨ dissolves)

theorem addedRange (blood : Prop) (dissolves : Prop) : ¬(extended «rabbi-shimon-b-lakish» blood dissolves ↔ extended «rabbi-shimon-b-lakish» blood (¬dissolves)) ↔ ¬blood := by
  unfold extended at *
  grind

theorem twoExclusions (blood : Prop) (dissolves : Prop) : (¬extended «rabbi-shimon-b-lakish» blood dissolves ↔ ¬blood ∧ ¬dissolves) ∧ (¬first False ∧ extended «rabbi-shimon-b-lakish» False True) := by
  unfold first extended at *
  grind

end Talmud.ReciprocalSigns
