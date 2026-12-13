import VerifiedTalmud.Catalog

namespace Talmud.BedStrapsObjection
open Catalog

/- SOURCE: Sanhedrin 20a:15–16.
MODELING: Rabban Shimon ben Gamliel's direction to release straps challenges identification with a bed assumed to lack them. No inference of unique identification as leather. -/

def direction (p : Person) (straps : Prop) (loosened : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (loosened → straps)

def candidate (goodFortune : Prop) (straps : Prop) := goodFortune → ¬straps

theorem excludingACandidate (goodFortune : Prop) (straps : Prop) (loosened : Prop) : direction «rabban-shimon-b-gamliel-(ii)» straps loosened → candidate goodFortune straps → loosened → ¬goodFortune := by
  unfold direction candidate at *
  grind

theorem limitOfNegativeEvidence (goodFortune : Prop) (straps : Prop) (loosened : Prop) : ¬goodFortune → ¬loosened → candidate goodFortune straps ∧ direction «rabban-shimon-b-gamliel-(ii)» True loosened ∧ direction «rabban-shimon-b-gamliel-(ii)» False loosened := by
  unfold direction candidate at *
  grind

end Talmud.BedStrapsObjection
