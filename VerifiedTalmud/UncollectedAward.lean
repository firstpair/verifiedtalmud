import VerifiedTalmud.Catalog

namespace Talmud.UncollectedAward
open Catalog

/- SOURCE: Ketubot 41b:11–12.
MODELING: Shimon requires collection before the father’s death, contrasting with judgment before death. Hold adulthood later than all events. English paragraphs ten and eleven follow an omitted chapter closing. -/

def passes (p : Person) (collection : Nat) (death : Nat) := p=«shimon-bar-yochai» ∧ (collection<death)

theorem criterion (collection : Nat) (death : Nat) (judgment : Nat) : judgment<death ∧ ¬passes «shimon-bar-yochai» collection death ↔ judgment<death ∧ death≤collection := by
  unfold passes at *
  grind

theorem consequence (collection : Nat) (death : Nat) (j : Nat) (h : j≤collection) (k : passes «shimon-bar-yochai» collection death) : j<death := by
  unfold passes at *
  grind

end Talmud.UncollectedAward
