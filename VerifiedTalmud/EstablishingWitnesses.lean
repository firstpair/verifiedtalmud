import VerifiedTalmud.Catalog

namespace Talmud.EstablishingWitnesses
open Catalog

/- SOURCE: Makkot 6a:5–7.
MODELING: Rava distinguishes parties to an event from witnesses establishing it. Treat a party as outside the evidentiary group. Compare testing every observer with testing only disqualification among establishing witnesses. -/

def scope (p : Person) (participant : Prop) (establishes : Prop) := p=rava ∧ (participant → ¬establishes)

def defect (establishes : Prop) (disqualified : Prop) := disqualified ∧ establishes

theorem partyAlone (participant : Prop) (establishes : Prop) (disqualified : Prop) : scope rava participant establishes → participant → ¬defect establishes disqualified := by
  unfold scope defect at *
  grind

theorem whatTheBroaderTestAdds (establishes : Prop) (disqualified : Prop) : disqualified ∧ ¬defect establishes disqualified ↔ disqualified ∧ ¬establishes := by
  unfold defect at *
  grind

end Talmud.EstablishingWitnesses
