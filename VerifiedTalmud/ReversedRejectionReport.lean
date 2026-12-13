import VerifiedTalmud.Catalog

namespace Talmud.ReversedRejectionReport
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 1:2:3.
MODELING: Use both orders explicitly reported and test the motive for reversal assuming later use of the offering precludes rejection in a matched case. The proposed match is conditional. -/

def initial (p : Person) (johnRejects : Prop) (lakishRejects : Prop) := p=«rabbi-yochanan-b-napacha» ∧ johnRejects ∧ ¬lakishRejects

def reversed (p : Person) (johnRejects : Prop) (lakishRejects : Prop) := p=«rabbi-shimon-b-lakish» ∧ lakishRejects ∧ ¬johnRejects

def consistent (johnRejects : Prop) (laterUse : Prop) := laterUse → ¬johnRejects

theorem constraintOnTransmission (johnRejects : Prop) (lakishRejects : Prop) (laterUse : Prop) : initial «rabbi-yochanan-b-napacha» johnRejects lakishRejects ∨ reversed «rabbi-shimon-b-lakish» johnRejects lakishRejects → consistent johnRejects laterUse → laterUse → reversed «rabbi-shimon-b-lakish» johnRejects lakishRejects ∧ ¬initial «rabbi-yochanan-b-napacha» johnRejects lakishRejects := by
  unfold initial reversed consistent at *
  grind

theorem noParallelAvailable (laterUse : Prop) : ¬laterUse → consistent True laterUse ∧ consistent False laterUse ∧ initial «rabbi-yochanan-b-napacha» True False ∧ reversed «rabbi-shimon-b-lakish» False True := by
  unfold initial reversed consistent at *
  grind

end Talmud.ReversedRejectionReport
