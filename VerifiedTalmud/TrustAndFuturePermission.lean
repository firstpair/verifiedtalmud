import VerifiedTalmud.Catalog

namespace Talmud.TrustAndFuturePermission
open Catalog

/- SOURCE: Sotah 7a:11–12.
MODELING: Model Yose's proposed transfer from the stricter case and the Sages' reply in terms of whether a later permission remains possible. The latter is a defeater, not a proof of actual misconduct. -/

def inference (p : Person) (sourceTrusted : Prop) (targetTrusted : Prop) := p=«rabbi-yose-b-chalafta» ∧ (sourceTrusted → targetTrusted)

def qualified (sourceTrusted : Prop) (targetTrusted : Prop) (laterSource : Prop) (laterTarget : Prop) := sourceTrusted ∧ (laterSource → laterTarget) → targetTrusted

theorem defeatingCircumstances (sourceTrusted : Prop) (targetTrusted : Prop) (laterSource : Prop) (laterTarget : Prop) : qualified sourceTrusted targetTrusted laterSource laterTarget ∧ ¬inference «rabbi-yose-b-chalafta» sourceTrusted targetTrusted ↔ sourceTrusted ∧ ¬targetTrusted ∧ laterSource ∧ ¬laterTarget := by
  unfold inference qualified at *
  grind

theorem restoringTheComparison (sourceTrusted : Prop) (targetTrusted : Prop) (laterSource : Prop) (laterTarget : Prop) : laterTarget → (qualified sourceTrusted targetTrusted laterSource laterTarget ↔ inference «rabbi-yose-b-chalafta» sourceTrusted targetTrusted) := by
  unfold inference qualified at *
  grind

end Talmud.TrustAndFuturePermission
