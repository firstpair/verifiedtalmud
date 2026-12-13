import VerifiedTalmud.Catalog

namespace Talmud.InferredCounsel
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:11.
MODELING: Separate the scribe's causal explanation of loss of support from Eleazar's denial of intent. The model concerns the narrated case, without generalizing the legal premise. -/

def denial (p : Person) (intended : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬intended

def sequence (demand : Prop) (support : Prop) (outcome : Prop) := outcome ∧ (outcome → demand) ∧ (demand → ¬support)

theorem causationVersusIntent (intended : Prop) (demand : Prop) (support : Prop) (outcome : Prop) : sequence demand support outcome → denial «rabbi-elazar-b-pedat» intended → demand ∧ ¬support ∧ ¬(¬support → intended) := by
  unfold denial sequence at *
  grind

theorem preservedSupport (demand : Prop) (support : Prop) (outcome : Prop) : (demand → ¬support) → (outcome → demand) → support → ¬demand ∧ ¬outcome := by
  grind

end Talmud.InferredCounsel
