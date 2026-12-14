import VerifiedTalmud.Catalog

namespace Talmud.PeaceAndTitle
open Catalog

/- SOURCE: Gittin 59b:3–4.
MODELING: Compare the two stated takings. Full distinguishes full robbery from a prohibition grounded only in peace. Do not infer a remedy. -/

def peace (found : Prop) (olives : Prop) (full : Prop) := (found ∨ olives) → ¬full

def yose (p : Person) (found : Prop) (olives : Prop) (full : Prop) := p=«rabbi-yose-b-chalafta» ∧ (found ∨ olives → full)

theorem exactScope (found : Prop) (olives : Prop) (full : Prop) : ¬(peace found olives full ↔ yose «rabbi-yose-b-chalafta» found olives full) ↔ found ∨ olives := by
  unfold peace yose at *
  grind

theorem uniformityAcrossExamples (full : Prop) : yose «rabbi-yose-b-chalafta» True False full ↔ yose «rabbi-yose-b-chalafta» False True full := by
  unfold yose at *
  grind

end Talmud.PeaceAndTitle
