import VerifiedTalmud.Catalog

namespace Talmud.SapConcession
open Catalog

/- SOURCE: Niddah 8b:6–8.
MODELING: Track the proposed concession for nonfruiting trees and the final refusal to concede. Rabbi Yohanan identifies the pro-sap sages there with Rabbi Eliezer. Their affirmative testimony is not automatically the opponents' testimony. -/

def broad (p : Person) (sapFruit : Prop) := p=Person.eliezer ∧ sapFruit

def concession (fruiting : Prop) (sapFruit : Prop) := (sapFruit ↔ ¬fruiting)

def refusal (sapFruit : Prop) := ¬sapFruit

theorem proposedAgreement (fruiting : Prop) (sapFruit : Prop) : broad Person.eliezer sapFruit → (concession fruiting sapFruit ↔ ¬fruiting) := by
  unfold broad concession at *
  grind

theorem separatingTestimony (fruiting : Prop) (sapFruit : Prop) : broad Person.eliezer sapFruit ∧ concession fruiting sapFruit ∧ ¬refusal sapFruit ↔ ¬fruiting ∧ sapFruit := by
  unfold broad concession refusal at *
  grind

end Talmud.SapConcession
