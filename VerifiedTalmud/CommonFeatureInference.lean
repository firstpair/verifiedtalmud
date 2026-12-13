import VerifiedTalmud.Catalog

namespace Talmud.CommonFeatureInference
open Catalog

/- SOURCE: Bava Kamma 88a:7–10.
MODELING: Analyze the shared-feature step in the exchange begun by Ulla as a proposed inference only. Specific features label the two separate replies. They do not establish a general rule by themselves. -/

def common (allDuties : Prop) (testifies : Prop) := ¬allDuties → ¬testifies

def narrow (testifies : Prop) (specificA : Prop) (specificB : Prop) := (specificA → ¬testifies) ∧ (specificB → ¬testifies)

theorem newCase (allDuties : Prop) (specificA : Prop) (specificB : Prop) : ¬allDuties → ¬specificA → ¬specificB → narrow True specificA specificB ∧ ¬common allDuties True := by
  unfold common narrow at *
  grind

theorem necessaryCountermodel (allDuties : Prop) (testifies : Prop) (specificA : Prop) (specificB : Prop) : narrow testifies specificA specificB → ¬common allDuties testifies → testifies ∧ ¬allDuties ∧ ¬specificA ∧ ¬specificB := by
  unfold common narrow at *
  grind

end Talmud.CommonFeatureInference
