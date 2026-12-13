import VerifiedTalmud.Catalog

namespace Talmud.WrittenAndOralObservance
open Catalog

/- SOURCE: Yoma 28b:10.
MODELING: In the report about Abraham distinguish both branches of Torah. Treat joining cooked foods as an example required under full oral observance, not sufficient proof of it. Preserve Rav or Rav Ashi as alternatives. -/

def report (p : Person) (written : Prop) (oral : Prop) (joining : Prop) (allRules : Prop) := p=«abraham» ∧ (allRules ↔ written ∧ oral) ∧ (oral → joining)

theorem limitingCase (written : Prop) (oral : Prop) (joining : Prop) (allRules : Prop) : report «abraham» written oral joining allRules → ¬joining → ¬oral ∧ ¬allRules := by
  unfold report at *
  grind

theorem exampleInsufficient  : report «abraham» True True True True ∧ report «abraham» True False True False := by
  unfold report at *
  grind

end Talmud.WrittenAndOralObservance
