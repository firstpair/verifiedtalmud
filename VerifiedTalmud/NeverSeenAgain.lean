import VerifiedTalmud.Catalog

namespace Talmud.NeverSeenAgain
open Catalog

/- SOURCE: Moed Katan 26a:5.
MODELING: Reish Lakish's objection and Rabbi Yohanan's answer on Elijah. Separate literal survival from the mourner's loss of all future contact. -/

def objection (p : Person) (alive : Prop) (likeDeath : Prop) := p=«rabbi-shimon-b-lakish» ∧ (alive → ¬likeDeath)

def answer (p : Person) (finalSeparation : Prop) (likeDeath : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (finalSeparation → likeDeath)

theorem distinctSenses (alive : Prop) (finalSeparation : Prop) (likeDeath : Prop) : alive → finalSeparation → answer «rabbi-yochanan-b-napacha» finalSeparation likeDeath → ¬objection «rabbi-shimon-b-lakish» alive likeDeath := by
  unfold objection answer at *
  grind

theorem costOfReconciliation (alive : Prop) (finalSeparation : Prop) (likeDeath : Prop) : finalSeparation → answer «rabbi-yochanan-b-napacha» finalSeparation likeDeath → objection «rabbi-shimon-b-lakish» alive likeDeath → ¬alive ∧ likeDeath := by
  unfold objection answer at *
  grind

end Talmud.NeverSeenAgain
