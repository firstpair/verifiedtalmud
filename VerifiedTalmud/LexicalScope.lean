import VerifiedTalmud.Catalog

namespace Talmud.LexicalScope
open Catalog

/- SOURCE: Avodah Zarah 28a:4.
MODELING: Isolate Abaye’s linguistic inference from the counterreading. Hold mild and severe cases disjoint. Covered means covered by the expression in the cited text, with no practical prescription. -/

def narrow (p : Person) (mild : Prop) (covered : Prop) := p=abaye ∧ (covered ↔ mild)

def broad (mild : Prop) (severe : Prop) (covered : Prop) := covered ↔ mild ∨ severe

theorem contestedInstance (mild : Prop) (severe : Prop) (covered : Prop) : narrow abaye mild covered ∧ ¬broad mild severe covered ↔ ¬covered ∧ ¬mild ∧ severe := by
  unfold narrow broad at *
  grind

theorem sharedEvidence (mild : Prop) (severe : Prop) (covered : Prop) : mild → (narrow abaye mild covered ↔ broad mild severe covered) ∧ (broad mild severe covered ↔ covered) := by
  unfold narrow broad at *
  grind

end Talmud.LexicalScope
