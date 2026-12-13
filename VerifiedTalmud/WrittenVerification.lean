import VerifiedTalmud.Catalog

namespace Talmud.WrittenVerification
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:1:6.
MODELING: Gamliel’s son distinguishes acquired deafness. Model availability of this writing route alone. -/

def route (p : Person) (prior : Prop) (wrote : Prop) (confirmed : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ prior ∧ wrote ∧ confirmed

theorem signatureGap (prior : Prop) (wrote : Prop) (confirmed : Prop) : prior → wrote → (¬route «rabban-shimon-b-gamliel-(ii)» prior wrote confirmed ↔ ¬confirmed) := by
  unfold route at *
  grind

theorem birthDistinction (wrote : Prop) (confirmed : Prop) : route «rabban-shimon-b-gamliel-(ii)» True wrote confirmed ∧ ¬route «rabban-shimon-b-gamliel-(ii)» False wrote confirmed ↔ wrote ∧ confirmed := by
  unfold route at *
  grind

end Talmud.WrittenVerification
