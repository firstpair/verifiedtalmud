import VerifiedTalmud.Catalog

namespace Talmud.SilentAssumption
open Catalog

/- SOURCE: Kiddushin 50a:4.
MODELING: Test Yosef's inference in the no-deception case against Abaye's suggestion of stringency. Restrict possible explanations to these two. -/

def explain (binding : Prop) (strictness : Prop) (ignored : Prop) := binding ↔ ignored ∨ strictness

def deduction (p : Person) (binding : Prop) (ignored : Prop) := p=«rav-yosef-b-chiyya» ∧ (binding → ignored)

def alternative (p : Person) (strictness : Prop) (ignored : Prop) := p=abaye ∧ strictness ∧ ¬ignored

theorem exactObstruction (binding : Prop) (strictness : Prop) (ignored : Prop) : explain binding strictness ignored → (¬deduction «rav-yosef-b-chiyya» binding ignored ↔ alternative abaye strictness ignored) := by
  unfold explain deduction alternative at *
  grind

theorem removingStringency (binding : Prop) (strictness : Prop) (ignored : Prop) : explain binding strictness ignored → ¬strictness → (binding ↔ ignored) := by
  unfold explain at *
  grind

end Talmud.SilentAssumption
