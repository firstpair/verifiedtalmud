import VerifiedTalmud.Catalog

namespace Talmud.HearingAndSpeech
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:5.
MODELING: Contrast Rabbi's stated general category with the inability to make declarations singled out by Yohanan. No medical classification is implied. -/

def general (p : Person) (hears : Prop) (speaks : Prop) := p=rabi ∧ ¬hears ∧ ¬speaks

def declaration (p : Person) (speaks : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬speaks

theorem widerImpediment (hears : Prop) (speaks : Prop) : general rabi hears speaks → declaration «rabbi-yochanan-b-napacha» speaks := by
  unfold general declaration at *
  grind

theorem counterexampleClass (hears : Prop) (speaks : Prop) : declaration «rabbi-yochanan-b-napacha» speaks ∧ ¬general rabi hears speaks ↔ hears ∧ ¬speaks := by
  unfold general declaration at *
  grind

end Talmud.HearingAndSpeech
