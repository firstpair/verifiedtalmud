import VerifiedTalmud.Catalog

namespace Talmud.AuthorityComparison
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 6:10:4.
MODELING: Abbahu's consolation assumes acceptance below and contrasts freedom from defects and enduring authority above. Treat the a fortiori step as a conditional argument, not an empirical proof. -/

def argument (p : Person) (earthly : Prop) (honest : Prop) (permanent : Prop) (accept : Prop) := p=«rabbi-abahu» ∧ (earthly ∧ honest ∧ permanent → accept)

theorem failureAnalysis (earthly : Prop) (honest : Prop) (permanent : Prop) (accept : Prop) : earthly → ¬accept → argument «rabbi-abahu» earthly honest permanent accept → ¬honest ∨ ¬permanent := by
  unfold argument at *
  grind

theorem directionMatters (honest : Prop) (permanent : Prop) : honest → permanent → argument «rabbi-abahu» False honest permanent True ∧ ¬argument «rabbi-abahu» True honest permanent False := by
  unfold argument at *
  grind

end Talmud.AuthorityComparison
