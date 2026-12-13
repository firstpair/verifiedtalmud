import VerifiedTalmud.Catalog

namespace Talmud.InterpreterHumility
open Catalog

/- SOURCE: Sotah 40a:6.
MODELING: Abbahu’s before-and-after assessment and the contrast he observed in Abba of Acre. Encode the reported change as triggered only in this vignette. -/

def contrast (p : Person) (distinct : Prop) (minded : Prop) := p=«rabbi-abba-from-acre» ∧ distinct ∧ ¬minded

def evaluation (p : Person) (distinct : Prop) (minded : Prop) (initial : Prop) (revised : Prop) := p=«rabbi-abahu» ∧ initial ∧ (distinct → ¬minded → ¬revised)

theorem selfCorrection (distinct : Prop) (minded : Prop) (initial : Prop) (revised : Prop) : contrast «rabbi-abba-from-acre» distinct minded → evaluation «rabbi-abahu» distinct minded initial revised → ¬(initial ↔ revised) := by
  unfold contrast evaluation at *
  grind

theorem whatMatters (distinct : Prop) (minded : Prop) (initial : Prop) (revised : Prop) : evaluation «rabbi-abahu» distinct minded initial revised → distinct → revised → minded := by
  unfold evaluation at *
  grind

end Talmud.InterpreterHumility
