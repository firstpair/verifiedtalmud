import VerifiedTalmud.Catalog

namespace Talmud.SpeechAndHearing
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:1:21.
MODELING: Use Jonah's counterexamples to universal application of the twofold impairment formula. Test a context needing speech against the strict twofold category. -/

def narrow (speaks : Prop) (hears : Prop) := ¬speaks ∧ ¬hears

def speech (p : Person) (speaks : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬speaks

theorem failureOfTheBlanketTest (speaks : Prop) (hears : Prop) : speech «rabbi-yochanan-b-napacha» speaks ∧ ¬narrow speaks hears ↔ hears ∧ ¬speaks := by
  unfold narrow speech at *
  grind

theorem informationLoss (speaks : Prop) (hears : Prop) : hears → (narrow speaks hears ↔ narrow (¬speaks) hears) ∧ ¬(speech «rabbi-yochanan-b-napacha» speaks ↔ speech «rabbi-yochanan-b-napacha» (¬speaks)) := by
  unfold narrow speech at *
  grind

end Talmud.SpeechAndHearing
