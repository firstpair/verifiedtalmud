import VerifiedTalmud.Catalog

namespace Talmud.AgreementIsNotDecision
open Catalog

/- SOURCE: Yevamot 67a:12.
MODELING: Ashi distinguishes endorsing Yose's reasons from accepting the ruling. Model the challenged inference as erasing the possibility of continued dissent. -/

def response (p : Person) (reasons : Prop) (adopted : Prop) (dissent : Prop) := p=«rav-ashi» ∧ reasons ∧ (adopted → ¬dissent)

def stronger (reasons : Prop) (adopted : Prop) := reasons → adopted

theorem continuedDisagreement (reasons : Prop) (adopted : Prop) (dissent : Prop) : response «rav-ashi» reasons adopted dissent → dissent → ¬adopted ∧ ¬stronger reasons adopted := by
  unfold response stronger at *
  grind

theorem evidenceUnderdeterminesTheOutcome (reasons : Prop) (dissent : Prop) : reasons → ¬dissent → response «rav-ashi» reasons True dissent ∧ response «rav-ashi» reasons False dissent := by
  unfold response at *
  grind

end Talmud.AgreementIsNotDecision
