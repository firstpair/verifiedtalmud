import VerifiedTalmud.Catalog

namespace Talmud.AsymmetricCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:7:1–2.
MODELING: Compare the Mishnah's opening-stage contrast and the Gemara's one-versus-four act distinction. Restrict the universe to the four listed legal acts. CommonAct denotes the one route available to both sides. Leave the later qualification outside the initial comparison. -/

def opening (brothers : Prop) (firstStage : Prop) := brothers ∨ firstStage

def breadth (brothers : Prop) (commonAct : Prop) := brothers ∨ commonAct

theorem twoIndependentFilters (brothers : Prop) (firstStage : Prop) (commonAct : Prop) : ¬brothers → (opening brothers firstStage ∧ breadth brothers commonAct ↔ firstStage ∧ commonAct) := by
  unfold opening breadth at *
  grind

theorem identifyingTheWiderSide (brothers : Prop) (firstStage : Prop) (commonAct : Prop) : opening brothers firstStage → breadth brothers commonAct → ¬(firstStage ∧ commonAct) → brothers := by
  unfold opening breadth at *
  grind

end Talmud.AsymmetricCapacity
