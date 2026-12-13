import VerifiedTalmud.Catalog

namespace Talmud.HiddenIntention
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:10.
MODELING: Compare the mocking use of the words with Rabbi Abbahu's interpretation of the original motive. Known means accessible to human observation. The same utterance is stipulated in the comparison. -/

def reading (p : Person) (mockery : Prop) (tribes : Prop) (known : Prop) := p=«rabbi-abahu» ∧ tribes ∧ ¬known ∧ ¬mockery

def shortcut (spoken : Prop) (mockery : Prop) := spoken → mockery

theorem counterexampleToSurfaceInference (spoken : Prop) (mockery : Prop) (tribes : Prop) (known : Prop) : reading «rabbi-abahu» mockery tribes known → spoken → ¬shortcut spoken mockery ∧ ¬known := by
  unfold reading shortcut at *
  grind

theorem limitOfMotiveTest (spoken : Prop) (mockery : Prop) (tribes : Prop) (known : Prop) : spoken → ¬mockery → (reading «rabbi-abahu» mockery tribes known ↔ tribes ∧ ¬known) := by
  unfold reading at *
  grind

end Talmud.HiddenIntention
