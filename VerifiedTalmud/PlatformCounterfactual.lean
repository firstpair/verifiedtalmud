import VerifiedTalmud.Catalog

namespace Talmud.PlatformCounterfactual
open Catalog

/- SOURCE: Shabbat 118b:12.
MODELING: Use Yose's declaration as willingness to ascend when asked despite his knowledge of non-priesthood. Do not infer he was asked or performed any ritual. -/

def account (p : Person) (priest : Prop) (asked : Prop) (ascends : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬priest ∧ (asked → ascends)

theorem counterfactualConflict (priest : Prop) (asked : Prop) (ascends : Prop) : account «rabbi-yose-b-chalafta» priest asked ascends → (ascends → priest) → ¬asked ∧ ¬ascends := by
  unfold account at *
  grind

theorem actualRequestUndecidable  : account «rabbi-yose-b-chalafta» False False False ∧ account «rabbi-yose-b-chalafta» False True True ∧ ¬account «rabbi-yose-b-chalafta» False True False := by
  unfold account at *
  grind

end Talmud.PlatformCounterfactual
