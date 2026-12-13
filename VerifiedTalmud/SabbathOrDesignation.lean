import VerifiedTalmud.Catalog

namespace Talmud.SabbathOrDesignation
open Catalog

/- SOURCE: Beitzah 35a:6–8.
MODELING: Test rival explanations of the restriction for produce still subject to tithing. Rav Shimi's attribution of the earlier reasoning to Rabbi Eliezer is separate. -/

def dayTest (liable : Prop) (sabbath : Prop) (restricted : Prop) := restricted ↔ liable ∧ sabbath

def choiceTest (liable : Prop) (explicitChoice : Prop) (restricted : Prop) := restricted ↔ liable ∧ explicitChoice

theorem confounding (liable : Prop) (sabbath : Prop) (explicitChoice : Prop) (restricted : Prop) : sabbath → explicitChoice → (dayTest liable sabbath restricted ↔ choiceTest liable explicitChoice restricted) := by
  unfold dayTest choiceTest at *
  grind

theorem discriminatingEvidence (liable : Prop) (sabbath : Prop) (explicitChoice : Prop) (restricted : Prop) : ¬(dayTest liable sabbath restricted ↔ choiceTest liable explicitChoice restricted) ↔ liable ∧ ¬(sabbath ↔ explicitChoice) := by
  unfold dayTest choiceTest at *
  grind

end Talmud.SabbathOrDesignation
