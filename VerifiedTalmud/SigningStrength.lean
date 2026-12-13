import VerifiedTalmud.Catalog

namespace Talmud.SigningStrength
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:1:7.
MODELING: Contrast personal presentation in Yasa’s initial report of Johanan with delivery by another. Use Mana’s asymmetry as a separate condition on evidence. -/

def initial (p : Person) (selfDelivery : Prop) := p=«rabbi-yochanan-b-napacha» ∧ selfDelivery

def supported (signedPair : Prop) := signedPair

def indifferent (writtenPair : Prop) (signedPair : Prop) := writtenPair ∨ signedPair

theorem twoIndependentDefects (selfDelivery : Prop) (writtenPair : Prop) (signedPair : Prop) : indifferent writtenPair signedPair ∧ ¬supported signedPair ∧ ¬initial «rabbi-yochanan-b-napacha» selfDelivery ↔ writtenPair ∧ ¬signedPair ∧ ¬selfDelivery := by
  unfold initial supported indifferent at *
  grind

theorem witnessSubstitution (selfDelivery : Prop) : ¬initial «rabbi-yochanan-b-napacha» selfDelivery → supported True ∧ ¬initial «rabbi-yochanan-b-napacha» selfDelivery := by
  unfold initial supported at *
  grind

end Talmud.SigningStrength
