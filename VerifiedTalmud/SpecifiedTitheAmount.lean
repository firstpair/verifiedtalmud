import VerifiedTalmud.Catalog

namespace Talmud.SpecifiedTitheAmount
open Catalog

/- SOURCE: Gittin 30b:12–13.
MODELING: Test Ashi's distinction for a specified measure assuming the homeowner can separate. Leave the unauthorized case open. -/

def report (p : Person) (fixed : Prop) (concern : Prop) (authority : Prop) := p=«rav-ashi» ∧ (authority → (concern ↔ ¬fixed))

theorem inferredAuthorityProblem (fixed : Prop) (concern : Prop) (authority : Prop) : report «rav-ashi» fixed concern authority → fixed → concern → ¬authority := by
  unfold report at *
  grind

theorem measuringEffect (fixed : Prop) (concern : Prop) (authority : Prop) : report «rav-ashi» fixed concern authority → authority → ∀ c : Prop, report «rav-ashi» (¬fixed) c authority → ¬(concern ↔ c) := by
  unfold report at *
  grind

end Talmud.SpecifiedTitheAmount
