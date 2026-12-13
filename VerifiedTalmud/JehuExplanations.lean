import VerifiedTalmud.Catalog

namespace Talmud.JehuExplanations
open Catalog

/- SOURCE: Sanhedrin 102a:1–2.
MODELING: Test two explanations of Jehu's error as sufficient grounds, without treating either account as a denial of the other. -/

def speech (p : Person) (words : Prop) (error : Prop) := p=abaye ∧ (words → error)

def sealView (p : Person) (signature : Prop) (error : Prop) := p=rava ∧ (signature → error)

theorem failureTest (words : Prop) (signature : Prop) (error : Prop) : ¬(speech abaye words error ↔ sealView rava signature error) ↔ ¬error ∧ ¬(words ↔ signature) := by
  unfold speech sealView at *
  grind

theorem observedOutcome (words : Prop) (signature : Prop) (error : Prop) : error → speech abaye words error ∧ sealView rava signature error ∧ speech abaye False error ∧ sealView rava False error := by
  unfold speech sealView at *
  grind

end Talmud.JehuExplanations
